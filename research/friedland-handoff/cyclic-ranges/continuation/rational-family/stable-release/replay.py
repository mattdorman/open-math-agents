"""Check the two stable-phase addenda above the frozen rational-lines theorem."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic


folder=Path(__file__).resolve().parent
original=folder.parent
pinned="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
base="FriedlandTwoFifthsPropagation"
lines="FriedlandRationalLines"
arithmetic="FriedlandStableResidues"
frozen={base:("43e3cefbef7cb7c3cc29f8313b5f6f328b2ee799451a5612ea5836471d5b7e63","29fcad4aae9c627bcfb8dfb16136048288a7fcc0bbed8889d4611a673db7a9ca"),
        lines:("89a88f0e6a313c076c79336fda566eef672670dcf7a93c001c2a2f9fdd24fbfd","a438bc710eac2202c1795474c8031edfb8492c5bab97f009ea81c8a2afe6a92d")}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def release(name):
    src=original/(name+".lean")
    rec=json.loads(src.with_suffix(".json").read_text())
    assert rec["exit"]==0 and rec["sha256"]==digest(src)
    body=src.read_text()
    body=body.replace("import RationalFamilySeeds\n",f"import {lines}\n").replace(
        "import FriedlandRationalAllWidths\n",f"import {lines}\n").replace(
        "import FriedlandPeriod120\n",f"import {base}\n")
    (folder/src.name).write_text(body)
    return rec["sha256"]

def check(src,cwd,lean,env):
    path=cwd/src.name
    if path.resolve()!=src.resolve():
        path.write_bytes(src.read_bytes())
    start=monotonic()
    log=folder/("replay-"+src.stem+".log")
    print("Checking",src.name,digest(src),flush=True)
    with log.open("w") as out:
        p=subprocess.Popen([str(lean),"-j1","-M15000","-DElab.async=false","-DwarningAsError=true",
                            "-DmaxErrors=4","-o",src.with_suffix(".olean").name,src.name],
                           cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT)
        _,status,res=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(status)
    if p.returncode:
        raise SystemExit(log.read_text()[-4800:])
    reports={}
    for text in log.read_text().splitlines():
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",text)
        assert m,text
        reports[m[1]]=m[2].split(", ") if m[2] else []
    assert list(reports)==re.findall(r"^#print axioms (.+)$",src.read_text(),re.M)
    assert all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in reports.values())
    return {"source":src.name,"sha256":digest(src),"oleanSHA256":digest(path.with_suffix(".olean")),
            "seconds":round(monotonic()-start,2),"peakMiB":round(res.ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)),
            "exit":0,"axiomReadbacks":reports}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final-module",help="Mathematical conclusions module, without its .lean suffix")
    parser.add_argument("--prepare",action="store_true",help="Generate release imports from the checked local authoring files")
    parser.add_argument("--project",type=Path,help="Pinned formal-conjectures checkout")
    parser.add_argument("--lean",type=Path,help="Lean 4.33.1 binary")
    parser.add_argument("--base",type=Path,help="Published period-120 source")
    parser.add_argument("--lines",type=Path,help="Published rational-lines source")
    parser.add_argument("--verified-base-cache",type=Path,help="Directory with the pinned base .olean")
    parser.add_argument("--verified-lines-cache",type=Path,help="Directory with the pinned rational-lines .olean")
    parser.add_argument("--keep-cache",action="store_true")
    args=parser.parse_args()
    selected=[arithmetic]+([args.final_module] if args.final_module else [])
    assert all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",m) for m in selected)
    prepared={m:release(m) for m in selected} if args.prepare else None
    oma=next((x for x in folder.parents if x.name==".oma"),None)
    if not args.project and not oma:raise SystemExit("Specify --project and the published input paths")
    project=(args.project or oma/"formal-conjectures").resolve()
    lean=args.lean or (oma/"elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" if oma else Path("lean"))
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=project,text=True).strip()==pinned
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    assert "4.33.1" in version
    bsrc=args.base or original.parents[2]/"first-column/gap-431/propagation"/(base+".lean")
    lsrc=args.lines or original/(lines+".lean")
    deps=[(base,bsrc,args.verified_base_cache),(lines,lsrc,args.verified_lines_cache)]
    inputs={}
    for name,src,location in deps:
        assert src.name==name+".lean" and digest(src)==frozen[name][0]
        if location:
            assert digest(location/(name+".olean"))==frozen[name][1]
        inputs[name]={"sourceSHA256":frozen[name][0],"verifiedObject":frozen[name][1] if location else None}
    with tempfile.TemporaryDirectory(prefix="rational-phases-") as temp:
        cwd=folder/"public-cache" if args.keep_cache else Path(temp)
        cwd.mkdir(exist_ok=True)
        lake=project/".lake"
        libs=[cwd,*[p.resolve() for _,_,p in deps if p],lake/"build/lib/lean",
              *sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
        env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,libs)),"LEAN_NUM_THREADS":"1"}
        for name,src,location in deps:
            if location:
                shadow=cwd/(name+".olean")
                assert not shadow.exists() or digest(shadow)==frozen[name][1]
            else:
                inputs[name]["freshReplay"]=check(src,cwd,lean,env)
        modules=[check(folder/(m+".lean"),cwd,lean,env) for m in selected]
    data={"commit":pinned,"lean":version,"warningsAsErrors":True,"workers":1,
          "inputs":inputs,"sourceImportsRewrittenFrom":prepared,"publicModules":modules,
          "verifiedUTC":datetime.now(timezone.utc).isoformat()}
    receipt=folder/("verification.json" if args.final_module else "arithmetic-verification.json")
    receipt.write_text(json.dumps(data,indent=2)+"\n")
    print("Verified",modules[-1]["source"],modules[-1]["sha256"],flush=True)

if __name__=="__main__":
    main()
