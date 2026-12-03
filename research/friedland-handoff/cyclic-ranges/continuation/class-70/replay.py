"""Replay the previous exact-sector graph and the class-70 mixed-cap continuation."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

here=Path(__file__).resolve().parent
pinned="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
allow={"propext","Classical.choice","Quot.sound"}


def digest(path):
    key=sha256()
    with path.open("rb") as handle:
        for data in iter(lambda:handle.read(1024*1024),b""):
            key.update(data)
    return key.hexdigest()


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path,help="Pinned prepared formal-conjectures checkout")
    parser.add_argument("handoff",type=Path,help="research/friedland-handoff in the published repository")
    parser.add_argument("build",type=Path,help="Build directory for this entire verified graph")
    parser.add_argument("--lean",type=Path,required=True,help="Pinned Lean 4.33.1 executable")
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O to preserve integrity checks")
    fc,handoff,build,lean=(p.resolve() for p in (args.checkout,args.handoff,args.build,args.lean))
    compiler=subprocess.check_output([str(lean),"--version"],text=True).strip()
    assert "4.33.1" in compiler
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=fc,text=True).strip()==pinned
    manifest=json.loads((here/"class-70-manifest.json").read_text())
    assert manifest["pinned"]==pinned
    previous=handoff/"cyclic-ranges/continuation/finite-seeds/replay.py"
    metadata=json.loads(previous.with_name("verification.json").read_text())
    assert digest(previous)==manifest["previousReplaySHA256"] and digest(previous.with_name("verification.json"))==manifest["previousManifestSHA256"]
    build.mkdir(parents=True,exist_ok=True)
    subprocess.run([sys.executable,"-I",str(previous),str(fc),str(handoff),str(build),"--lean",str(lean)],check=True)
    lake=fc/".lake"
    libs=[build,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,libs)),"LEAN_NUM_THREADS":"1"}
    completed={}
    for external in ("FriedlandTwoFifthsPropagation","FriedlandExactSectors"):
        obj=build/(external+".olean")
        assert external in metadata["modules"] and obj.is_file()
        completed[external]=digest(obj)
    for rec in manifest["modules"]:
        name=rec["name"]
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name)
        original=here/(name+".lean")
        raw=original.read_bytes()
        assert sha256(raw).hexdigest()==rec["sha256"],original
        source=build/(name+".lean");obj=build/(name+".olean");log=build/(name+".log");out=build/(name+".class70-receipt.json")
        deps={d:completed[d] for d in rec["imports"]}
        if source.exists() and obj.exists() and out.exists():
            old=json.loads(out.read_text())
            if (old.get("exit")==0 and old.get("compiler")==compiler and old.get("pinned")==pinned
                and old.get("dependencies")==deps and old.get("sourceSHA256")==digest(source)==rec["sha256"]
                and old.get("oleanSHA256")==digest(obj)):
                completed[name]=old["oleanSHA256"]
                print("Using checked",name,flush=True)
                continue
        source.write_bytes(raw)
        print("Checking",name,flush=True)
        start=monotonic()
        with log.open("w") as sink:
            proc=subprocess.Popen([str(lean),"-j1","-M15000","-DElab.async=false","-DwarningAsError=true",
                                   "-DmaxErrors=5","-o",obj.name,source.name],cwd=build,env=env,
                                  stdout=sink,stderr=subprocess.STDOUT)
            _,status,usage=os.wait4(proc.pid,0)
            proc.returncode=os.waitstatus_to_exitcode(status)
        if proc.returncode:
            raise SystemExit(log.read_text()[-4800:])
        verdicts={}
        for entry in log.read_text().splitlines():
            m=re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",entry)
            assert m,entry
            verdicts[m[1]]=m[2].split(", ") if m[2] else []
        assert all(set(a)<=allow for a in verdicts.values()) and list(verdicts)==rec["readbacks"],name
        fact={"module":name,"sourceSHA256":digest(source),"oleanSHA256":digest(obj),"dependencies":deps,
              "pinned":pinned,"compiler":compiler,"workers":1,"warningsAsErrors":True,"exit":0,
              "seconds":round(monotonic()-start,2),"peakMiB":round(usage.ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)),
              "axiomReadbacks":verdicts,"verifiedUTC":datetime.now(timezone.utc).isoformat()}
        out.write_text(json.dumps(fact,indent=2)+"\n")
        completed[name]=fact["oleanSHA256"]
    assert manifest["modules"][-1]["name"]=="FriedlandSeventySolved"
    print("Verified the class-70 family, its plateaus, and the three remaining sectors.",flush=True)

if __name__=="__main__":
    main()
