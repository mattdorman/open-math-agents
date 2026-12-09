"""Replay the continuous-width result from immutable, original-import public Lean sources."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
import errno
import shutil
from pathlib import Path
import re
import subprocess
from time import monotonic

HERE = Path(__file__).resolve().parent
UPSTREAM = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
IMPORT = "import FormalConjectures.Arxiv.«0805.3777».TensorRank"
INPUTS = {
    "FriedlandNeighborWidths": ("FriedlandNeighborWidths.lean", None, "08a96f1b87f21ef6bc43f5e67cc8b3294b93cb55fc5de04846c2580877f85fbf"),
    "Friedland430Wrapped": ("Friedland430.lean", "Case430", "b933e2e9e9acd52ad7b26857efaa63abeff9a99a73fb67a2bf2250596a55c116"),
    "Friedland431Wrapped": ("Friedland431.lean", "Case431", "4923998df1a414d450dfd200df14a90d0443e021f3d1a6803c327d8e1c334cdc"),
}
EXTRA_WIDTHS = (464, 475, 507, 510, 511)

def hash_file(path):
    h = sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(1 << 20), b""):
            h.update(part)
    return h.hexdigest()

def compile_module(name, text, args, env, declared):
    source = args.build / (name + ".lean")
    obj = source.with_suffix(".olean")
    record = source.with_suffix(".receipt.json")
    digest = sha256(text.encode()).hexdigest()
    imports = re.findall(r"^import (\S+)$", text, re.M)
    dependencies = {m: hash_file(args.build/(m+".olean")) for m in imports
                    if (args.build/(m+".olean")).is_file()}
    if record.exists() and source.exists() and obj.exists():
        previous = json.loads(record.read_text())
        if (previous.get("sourceSHA256") == digest == hash_file(source)
            and previous.get("objectSHA256") == hash_file(obj)
            and previous.get("lean") == args.version and previous.get("exit")==0
            and previous.get("dependencies", {}) == dependencies):
            return previous
    source.write_text(text)
    start = monotonic()
    log = source.with_suffix(".log")
    with log.open("w") as report:
        run = subprocess.Popen([str(args.lean), "-j1", "-M14500", "-DElab.async=false",
            "-DwarningAsError=true", "-DmaxErrors=6", "-o", obj.name, source.name],
            cwd=args.build, env=env, stdout=report, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(run.pid, 0)
        run.returncode = os.waitstatus_to_exitcode(status)
    if run.returncode:
        raise SystemExit(log.read_text()[-5500:])
    lines = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log.read_text()))
    for theorem in declared:
        if theorem not in lines or set(lines[theorem].split(", ")) != {"propext","Classical.choice","Quot.sound"}:
            raise SystemExit("Unexpected axiom report for " + theorem)
    result = dict(source=source.name, sourceSHA256=digest, objectSHA256=hash_file(obj), exit=0,
        seconds=round(monotonic()-start,2), peakMiB=round(usage.ru_maxrss/2**20), lean=args.version,
        axioms=lines, dependencies=dependencies, verifiedUTC=datetime.now(timezone.utc).isoformat())
    record.write_text(json.dumps(result, indent=2)+"\n")
    print(name, result["seconds"], "s", flush=True)
    return result


def extra_module(b,args,env):
    name="Friedland"+str(b)
    if args.local_layout:
        folder=args.handoff/"first-column/gap-431/additional/lean-formal"/str(b)
        receipt=folder/"rank-verification.json"
    else:
        folder=HERE/"endpoints"
        receipt=folder/(name+".verification.json")
    evidence=json.loads(receipt.read_text())
    public=folder/(name+".lean")
    text=public.read_text()+evidence["auditAppend"]
    assert hash_file(public)==evidence["sourceSHA256"]
    assert sha256(text.encode()).hexdigest()==evidence["compilerInputSHA256"]
    assert evidence["logicalModule"]==name and evidence["pinnedFormalConjectures"]==UPSTREAM
    assert evidence["exit"]==0 and evidence["warningsAsErrors"]
    assert set(evidence["axioms"])=={"propext","Classical.choice","Quot.sound"}
    object_path=folder/(name+".olean")
    if args.local_layout and object_path.is_file():
        # Reuse the actual one-thread kernel replay whose source and object
        # hashes we have just checked. Fresh public checkouts recompile below.
        assert hash_file(object_path)==evidence["oleanSHA256"] and evidence["lean"]==args.version
        target=args.build/(name+".olean")
        if target.exists():
            assert hash_file(target)==evidence["oleanSHA256"]
        else:
            try:
                os.link(object_path,target)
            except OSError as error:
                if error.errno!=errno.EXDEV:
                    raise
                shutil.copyfile(object_path,target)
                assert hash_file(target)==evidence["oleanSHA256"]
        summary=dict(source=name+".lean",sourceSHA256=evidence["compilerInputSHA256"],
            objectSHA256=evidence["oleanSHA256"],exit=0,lean=args.version,
            seconds=evidence["seconds"],peakMiB=evidence["peakMiB"],dependencies={},
            axioms={name+".rank":", ".join(evidence["axioms"])},verifiedUTC=evidence["verifiedUTC"])
        (args.build/(name+".receipt.json")).write_text(json.dumps(summary,indent=2)+"\n")
        return
    compile_module(name,text,args,env,[name+".rank"])

def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable all certificate integrity checks.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path,help="Pinned formal-conjectures checkout with built library")
    parser.add_argument("handoff",type=Path,help="Research handoff directory with the three previous source files")
    parser.add_argument("build",type=Path,help="Build/cache directory for the replay")
    parser.add_argument("--lean",type=Path,required=True,help="Lean 4.33.1 executable")
    parser.add_argument("--only",choices=[*INPUTS,"range","templates","tops"])
    parser.add_argument("--local-layout",action="store_true",help="Select already checked files in the research checkout")
    args=parser.parse_args()
    args.build=args.build.resolve()
    args.build.mkdir(parents=True,exist_ok=True)
    args.lean=args.lean.resolve()
    args.checkout=args.checkout.resolve()
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=args.checkout,text=True).strip()!=UPSTREAM:
        raise SystemExit("Unexpected formal-conjectures revision")
    args.version=subprocess.check_output([str(args.lean),"--version"],text=True).strip()
    if "4.33.1" not in args.version:
        raise SystemExit("Unexpected Lean toolchain")
    lake=args.checkout/".lake"
    paths=[args.build,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_PATH":os.pathsep.join(map(str,paths))}
    local_paths={"FriedlandNeighborWidths":"first-column/neighboring-widths/FriedlandNeighborWidths.lean",
        "Friedland430Wrapped":"first-column/gap-430/orbit-lean/Friedland430Compact.lean",
        "Friedland431Wrapped":"first-column/gap-431/orbit-lean/Friedland431Compact.lean"}
    for name,(public_name,namespace,digest) in INPUTS.items():
        if args.only and args.only!=name:
            continue
        source=args.handoff/(local_paths[name] if args.local_layout else public_name)
        if hash_file(source)!=digest:raise SystemExit("Incorrect input: "+str(source))
        text=source.read_text()
        declared=[]
        if namespace:
            assert text.startswith(IMPORT+"\n")
            doc_end=text.index("-/",text.index("/-!"))+2
            text=text[:doc_end]+"\n\nnamespace "+namespace+text[doc_end:]+"\nend "+namespace+"\n"
            theorem=namespace+"."+public_name[:-5]+".rank"
            text+="\n#print axioms "+theorem+"\n"
            declared=[theorem]
        compile_module(name,text,args,env,declared)
    if args.only in INPUTS:
        return
    targets = {"range":"FriedlandCyclicRanges","templates":"FriedlandPacketRules","tops":"FriedlandFiveTops"}
    for key,name in targets.items():
        if args.only and key!=args.only:
            continue
        if key=="tops":
            for b in EXTRA_WIDTHS:
                extra_module(b,args,env)
        text=(HERE/(name+".lean")).read_text()
        declared=re.findall(r"^#print axioms (\S+)$",text,re.M)
        compile_module(name,text,args,env,declared)

if __name__=="__main__":main()
