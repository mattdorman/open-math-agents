"""Replay the complete critical two-fifths line over its pinned Friedland prerequisites."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_file(path, expected):
    require(path.is_file() and digest(path) == expected, f"Source or object digest mismatch at {path}")


def check_audits(text, expected):
    actual = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)", line)
        require(m is not None, f"Unexpected Lean output: {line}")
        axioms = m[2].split(", ") if m[2] else []
        require(set(axioms) <= ALLOWED_AXIOMS, f"Additional axiom in {m[1]}")
        actual[m[1]] = axioms
    require(list(actual) == expected, f"Unexpected axiom reports: {list(actual)}")
    return actual


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Prepared formal-conjectures checkout")
    parser.add_argument("handoff", type=Path, help="Published research/friedland-handoff directory")
    parser.add_argument("build", type=Path, help="Directory for verified objects and receipts")
    parser.add_argument("--lean", type=Path, required=True, help="Lean 4.33.1 executable")
    parser.add_argument("--prior-cache", type=Path, help="Optional flat directory containing the immutable prerequisite objects")
    parser.add_argument("--known-unbalanced", type=Path, help="Optional pinned upstream proof, to include all smaller widths")
    parser.add_argument("--sources-only", action="store_true", help="Verify the source graph without compiling")
    args = parser.parse_args()
    spec = json.loads((HERE / "line-manifest.json").read_text())
    checkout, handoff, build, lean = (p.resolve() for p in (args.checkout,args.handoff,args.build,args.lean))
    previous = handoff / spec["previousReplay"]["path"]
    verify_file(previous, spec["previousReplay"]["sha256"])
    for item in spec["priorModules"]:
        verify_file(handoff / item["source"], item["sha256"])
    optional = args.known_unbalanced is not None
    if optional:
        verify_file(args.known_unbalanced, spec["unbalanced"]["sha256"])
    for item in spec["modules"]:
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",item["name"]), "Invalid Lean module name")
        verify_file(HERE / (item["name"] + ".lean"), item["sha256"])
    if args.sources_only:
        print("Verified the complete critical and optional source graphs.")
        return

    compiler = subprocess.check_output([str(lean), "--version"], text=True).strip()
    require("version 4.33.1" in compiler, "Use the pinned Lean 4.33.1 compiler")
    commit = subprocess.check_output(["git","rev-parse","HEAD"], cwd=checkout, text=True).strip()
    require(commit == spec["pinned"], "The formal-conjectures commit differs from the manifest")
    build.mkdir(parents=True, exist_ok=True)
    source_dirs = [build]
    if args.prior_cache:
        prior = args.prior_cache.resolve()
        for item in spec["priorModules"]:
            verify_file(prior / (item["name"]+".olean"), item["localOleanSHA256"])
        source_dirs.append(prior)
    else:
        subprocess.run([sys.executable, "-I", str(previous), str(checkout), str(handoff),
                        str(build), "--lean", str(lean)], check=True)
    lake = checkout / ".lake"
    source_dirs += [lake/"build/lib/lean", *sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env = {**os.environ, "LEAN_PATH":os.pathsep.join(map(str,source_dirs)), "LEAN_NUM_THREADS":"1"}
    records = []
    def compile_one(name, original, expected_sha, audits, options=()):
        src, obj, log = (build / (name+ext) for ext in (".lean",".olean",".log"))
        verify_file(original, expected_sha)
        if original.resolve() != src.resolve():
            shutil.copyfile(original, src)
        start = monotonic()
        print("Checking", name, flush=True)
        with log.open("w") as stream:
            proc = subprocess.run([str(lean), "-j1", "-M12500", "-DElab.async=false", "-DwarningAsError=true",
                                   *options, "-o", obj.name, src.name], cwd=build, env=env,
                                  stdout=stream, stderr=subprocess.STDOUT)
        require(proc.returncode == 0, log.read_text()[-4000:])
        verify_file(src, expected_sha)
        records.append({"name":name, "sourceSHA256":expected_sha, "oleanSHA256":digest(obj),
                        "seconds":round(monotonic()-start,2), "axioms":check_audits(log.read_text(), audits)})

    if optional:
        item = spec["unbalanced"]
        # The accepted upstream file contains two module docstrings.
        compile_one(item["name"], args.known_unbalanced, item["sha256"], [], ["-Dlinter.style.moduleDocstring=false"])
    for item in spec["modules"]:
        if optional or not item["optional"]:
            name = item["name"]
            compile_one(name, HERE/(name+".lean"), item["sha256"], item["audits"])
    result = {"compiler":compiler, "formalConjectures":commit, "modules":records,
              "criticalLineVerified":True, "smallWidthsVerified":optional}
    (build/"complete-line-verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Verified all 120 residue classes at every critical middle width.", flush=True)


if __name__ == "__main__":
    main()
