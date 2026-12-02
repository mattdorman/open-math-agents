"""Replay the two published Lean sources serially from a clean library path."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time


folder = Path(__file__).resolve().parent
prefix = "FriedlandTwoFifthsPropagation"
window = "FriedlandTwoFifthsGlobalWindow"
frozen = "43e3cefbef7cb7c3cc29f8313b5f6f328b2ee799451a5612ea5836471d5b7e63"
commit = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compile_source(lean, env, cwd, name):
    source = cwd / (name + ".lean")
    obj = cwd / (name + ".olean")
    log = folder / ("window-" + name + ".log")
    start = time.monotonic()
    print("Replaying", name, flush=True)
    with log.open("w") as handle:
        proc = subprocess.Popen([str(lean), "-j1", "-M15000", "-DElab.async=false",
                                 "-DwarningAsError=true", "-DmaxErrors=4", "-o", obj.name, source.name],
                                cwd=cwd, env=env, stdout=handle, stderr=subprocess.STDOUT)
        _, status, resources = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise SystemExit(log.read_text()[-4500:])
    reports = log.read_text().splitlines()
    assert reports and all(x.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]")
                           or x.endswith("does not depend on any axioms") for x in reports)
    return {"source": source.name, "sha256": digest(source), "bytes": source.stat().st_size,
            "exit": 0, "seconds": round(time.monotonic()-start, 2), "oleanSHA256": digest(obj),
            "peakMiB": round(resources.ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)),
            "axiomReadback": reports}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, help="Pinned formal-conjectures checkout")
    parser.add_argument("--lean", type=Path, help="Lean 4.33.1 executable")
    parser.add_argument("--prepare", action="store_true", help="Derive the release import from FriedlandGlobalWindow.lean")
    args = parser.parse_args()
    if args.prepare:
        module = (folder / "FriedlandGlobalWindow.lean").read_text()
        assert module.count("import FriedlandPeriod120\n") == 1 and module.count("from FriedlandPeriod120\n") == 1
        public = module.replace("import FriedlandPeriod120\n", "import " + prefix + "\n").replace(
                                "from FriedlandPeriod120\n", "from " + prefix + "\n")
        (folder / (window + ".lean")).write_text(public)
    assert digest(folder / (prefix + ".lean")) == frozen
    oma = next((p for p in folder.parents if p.name == ".oma"), None)
    if not args.project and not oma:
        raise SystemExit("--project is required outside the development checkout")
    project = (args.project or oma / "formal-conjectures").resolve()
    lean = args.lean or (oma / "elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" if oma else Path("lean"))
    head = subprocess.check_output(["git","rev-parse","HEAD"], cwd=project, text=True).strip()
    version = subprocess.check_output([str(lean),"--version"], text=True).strip()
    assert head == commit and "4.33.1" in version
    lake = project / ".lake"
    with tempfile.TemporaryDirectory(prefix="friedland-window-") as tmp:
        root = Path(tmp)
        libs = [root, lake / "build/lib/lean", *sorted((lake / "packages").glob("*/.lake/build/lib/lean"))]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libs)), "LEAN_NUM_THREADS": "1"}
        proof = []
        for name in [prefix,window]:
            (root / (name+".lean")).write_bytes((folder / (name+".lean")).read_bytes())
            proof.append(compile_source(lean,env,root,name))
    names = ["missed_classes","all_scales","all_critical_widths"]
    assert [line.split("'")[1] for line in proof[1]["axiomReadback"]] == ["FriedlandTwoFifthsWindow."+n for n in names]
    result = {"upstream":head,"lean":version,"workers":1,"warningsAsErrors":True,
              "frozenBaseSHA256":frozen,"modules":proof,"verifiedUTC":datetime.now(timezone.utc).isoformat()}
    (folder/"global-window-verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Verified",result["modules"][1]["sha256"],"over frozen",frozen,flush=True)


if __name__ == "__main__":
    main()
