"""Verify and replay the Friedland band with pinned Lean and mathlib."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
import json
import os
import re
import shutil
import subprocess
import tarfile
from time import monotonic

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def key(raw):
    return sha256(raw).hexdigest()


def file_key(path):
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()


def relative(value):
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts, f"Invalid relative path {value}")
    return Path(*path.parts)


def audits(log, expected):
    results = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)", line)
        if m:
            found = m[2].split(", ") if m[2] else []
            require(set(found) <= ALLOWED, f"Unexpected axiom reported for {m[1]}")
            results[m[1]] = found
    require(set(expected) <= results.keys(), f"Missing declared axiom reports for {set(expected)-results.keys()}")
    return results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Prepared pinned formal-conjectures checkout")
    parser.add_argument("handoff", type=Path, help="research/friedland-handoff in the public fork")
    parser.add_argument("build", type=Path, help="Directory for sources, checked objects and replay receipts")
    parser.add_argument("--lean", type=Path, required=True, help="Lean 4.33.1 executable")
    parser.add_argument("--known-unbalanced", type=Path, help="Pinned accepted upstream proof credited to ivillar")
    parser.add_argument("--cache", type=Path, help="Optional flat cache of already checked objects, validated by digest")
    parser.add_argument("--recheck", action="append", default=[], help="Compile this module even if its audited object is cached")
    parser.add_argument("--sources-only", action="store_true", help="Audit every source file, without invoking Lean")
    parser.add_argument("--fourth-slice", action="store_true", help="Also verify the fourth slice and combined band")
    parser.add_argument("--transfer-test", action="store_true", help="Also verify the residual bound and ten-width theorem")
    args = parser.parse_args()
    base_manifest = HERE/"manifest.json"
    spec = json.loads(base_manifest.read_text())
    extensions = []
    if args.fourth_slice or args.transfer_test:
        extensions.append(HERE/"fourth-slice"/"manifest.json")
    if args.transfer_test:
        extensions.append(HERE/"fourth-slice"/"transfer"/"manifest.json")
    for extension_path in extensions:
        extension = json.loads(extension_path.read_text())
        require(file_key(base_manifest) == extension["baseManifestSHA256"], "Extension base manifest mismatch")
        require(spec["entry"] == extension["baseEntry"], "Extension base theorem mismatch")
        spec["modules"].extend(extension["modules"])
        spec["entry"] = extension["entry"]
        base_manifest = extension_path
    checkout, handoff, build = (p.resolve() for p in (args.checkout, args.handoff, args.build))
    archive = HERE/relative(spec["archive"])
    require(file_key(archive) == spec["archiveSHA256"], "Finite certificate archive digest mismatch")
    archived = {}
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar.getmembers():
            require(member.isfile() and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean",member.name)
                    and member.name not in archived, f"Invalid proof archive entry {member.name}")
            archived[member.name] = tar.extractfile(member).read()
    source = {}
    known = args.known_unbalanced.resolve() if args.known_unbalanced else None
    for row in spec["modules"]:
        name, kind = row["name"], row["surface"]
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name) and name not in source, f"Invalid or repeated module {name}")
        require(all(dep in source for dep in row["imports"]), f"Unresolved import of {name}")
        if kind == "certificate":
            raw = archived.pop(row["member"])
        elif kind == "release":
            raw = (HERE/relative(row["path"])).read_bytes()
        elif kind == "handoff":
            raw = (handoff/relative(row["path"])).read_bytes()
        elif kind == "wrapped":
            original = (handoff/relative(row["path"])).read_bytes()
            require(key(original)==row["inputSHA256"], f"Historical source changed for {name}")
            code = original.decode()
            end = code.index("-/",code.index("/-!"))+2
            ns = row["namespace"]
            target = ns+"."+Path(row["path"]).stem+".rank"
            raw = (code[:end]+"\n\nnamespace "+ns+code[end:]+"\nend "+ns+"\n\n#print axioms "+target+"\n").encode()
        elif kind == "canonical":
            if known and known.is_file():
                raw = known.read_bytes()
            else:
                result = subprocess.run(["git","show",row["commit"]+":"+row["path"]],cwd=handoff,
                                        capture_output=True)
                require(result.returncode==0, "Supply the accepted source using --known-unbalanced; see README.md.")
                raw = result.stdout
        else:
            raise SystemExit("Unrecognized manifest source kind")
        require(key(raw)==row["sourceSHA256"] and len(raw)==row["bytes"], f"Lean source digest mismatch for {name}")
        source[name] = raw
    require(not archived, "Unexpected unused source in the finite certificate archive")
    print(f"Verified {len(source)} Lean source digests.", flush=True)
    if args.sources_only:
        return

    lean = args.lean.resolve()
    compiler = subprocess.check_output([str(lean),"--version"],text=True).strip()
    require("version "+spec["lean"] in compiler, "Lean version differs from the manifest")
    commit = subprocess.check_output(["git","rev-parse","HEAD"],cwd=checkout,text=True).strip()
    require(commit==spec["formalConjectures"], "formal-conjectures commit differs from the manifest")
    lake = checkout/".lake"
    build.mkdir(exist_ok=True, parents=True)
    require(build != HERE, "Choose a separate build directory")
    search = [build,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env = {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,search)),"LEAN_NUM_THREADS":"1"}
    cache = args.cache.resolve() if args.cache else None
    forced=set(args.recheck)
    require(not (forced-source.keys()), "An unknown module was requested for --recheck")
    expected = {row["name"]:row["objectSHA256"] for row in spec["modules"]}
    outputs, results = {}, []
    for row in spec["modules"]:
        name = row["name"]
        src, obj = build/(name+".lean"), build/(name+".olean")
        cached = cache/(name+".olean") if cache else None
        reusable = (name not in forced and cached is not None and cached.is_file()
                    and all(outputs[d]==expected[d] for d in row["imports"])
                    and file_key(cached)==row["objectSHA256"])
        if reusable:
            if not obj.exists() or obj.resolve()!=cached.resolve():
                if obj.is_symlink(): obj.unlink()
                shutil.copyfile(cached,obj)
            outputs[name]=row["objectSHA256"]
            results.append({"name":name,"state":"verified cached object","objectSHA256":outputs[name]})
            continue
        if obj.is_symlink(): obj.unlink()
        if src.is_symlink(): src.unlink()
        src.write_bytes(source[name])
        log = build/(name+".log")
        # The byte-identical accepted unbalanced proof contains a second module docstring.
        flags = ["-Dlinter.style.moduleDocstring=false"] if row["surface"]=="canonical" else []
        start=monotonic()
        print("Checking",name,flush=True)
        with log.open("w") as out:
            r=subprocess.run([str(lean),"-j1","-M15500","-DElab.async=false","-DwarningAsError=true",*flags,
                              "-o",obj.name,src.name],cwd=build,env=env,stdout=out,stderr=subprocess.STDOUT)
        require(r.returncode==0, f"{name} failed:\n{log.read_text()[-4000:]}")
        outputs[name]=file_key(obj)
        results.append({"name":name,"state":"compiled","objectSHA256":outputs[name],
                        "sourceSHA256":row["sourceSHA256"],"seconds":round(monotonic()-start,2),
                        "axioms":audits(log.read_text(),row["audits"])})
    result={"compiler":compiler,"formalConjectures":commit,"entry":spec["entry"],"modules":results,
            "compiled":sum(x["state"]=="compiled" for x in results),
            "cached":sum(x["state"]!="compiled" for x in results)}
    (build/"band-verification.json").write_text(json.dumps(result,indent=2)+"\n")
    if args.transfer_test:
        print(f"Verified {spec['entry']} on ten consecutive third dimensions.",flush=True)
        return
    width = "four" if args.fourth_slice else "three"
    print(f"Verified the exact generic rank across the {width}-slice band.",flush=True)


if __name__=="__main__":
    main()
