"""Verify the gluing obstructions against the pinned public period theorem."""
import argparse
from datetime import datetime,timezone
from hashlib import sha256
import json,os,re,subprocess
from pathlib import Path
from time import monotonic

HERE=Path(__file__).resolve().parent
PREFIX="FriedlandTwoFifthsPropagation"
PIN="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SOURCE="43e3cefbef7cb7c3cc29f8313b5f6f328b2ee799451a5612ea5836471d5b7e63"
def sha(p):
    return sha256(p.read_bytes()).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path)
    parser.add_argument("period",type=Path,help="FriedlandTwoFifthsPropagation.lean")
    parser.add_argument("build",type=Path)
    parser.add_argument("--lean",required=True,type=Path)
    parser.add_argument("--checked-base",type=Path,help="Optional previously audited matching period .olean")
    parser.add_argument("--period-receipt",type=Path,help="Required if reusing an object")
    args=parser.parse_args()
    if not __debug__:raise SystemExit("Run without -O.")
    fc=args.checkout.resolve();lean=args.lean.resolve();base=args.period.resolve();dest=args.build.resolve()
    dest.mkdir(exist_ok=True,parents=True)
    assert sha(base)==SOURCE and subprocess.check_output(["git","rev-parse","HEAD"],cwd=fc,text=True).strip()==PIN
    version=subprocess.check_output([str(lean),"--version"],text=True).strip();assert "4.33.1" in version
    lake=fc/".lake";paths=[dest,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,paths)),"LEAN_NUM_THREADS":"1"}
    names=["SharpGluingObstruction","NegativeSeedBound","OffRayGluing"]
    if (HERE/"OffRaySeedBound.lean").is_file():names.append("OffRaySeedBound")
    records=[]
    for name in [PREFIX]+names:
        root=HERE if (HERE/(name+".lean")).is_file() else HERE/"release"
        path=base if name==PREFIX else root/(name+".lean")
        src=dest/(name+".lean");obj=dest/(name+".olean");log=dest/(name+".log")
        src.write_bytes(path.read_bytes())
        if name==PREFIX and args.checked_base:
            evidence=json.loads(args.period_receipt.read_text())
            ref=next(k for k in evidence["modules"] if k["source"]==src.name)
            assert ref["exit"]==0 and sha(src)==ref["sha256"] and sha(args.checked_base)==ref["oleanSHA256"]
            if not obj.exists():os.link(args.checked_base,obj)
            assert sha(obj)==ref["oleanSHA256"]
            records.append(dict(source=src.name,sourceSHA256=sha(src),objectSHA256=sha(obj),
                exit=0,reuse="Previously checked exact public base"));continue
        start=monotonic()
        with log.open("w") as out:
            proc=subprocess.run([str(lean),"-j1","-M15200","-DElab.async=false","-DwarningAsError=true",
                "-o",obj.name,src.name],cwd=dest,env=env,stdout=out,stderr=subprocess.STDOUT)
        if proc.returncode:raise SystemExit(log.read_text()[-4000:])
        ax=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log.read_text()))
        for d in re.findall(r"^#print axioms (\S+)$",src.read_text(),re.M):
            assert d in ax and set(ax[d].split(", "))<={"propext","Classical.choice","Quot.sound"} or "'"+d+"' does not depend on any axioms" in log.read_text()
        assert "sorryAx" not in log.read_text()
        records.append(dict(source=src.name,sourceSHA256=sha(src),objectSHA256=sha(obj),axioms=ax,exit=0,seconds=round(monotonic()-start,2)))
        print("Verified",name,flush=True)
    (dest/"verification.json").write_text(json.dumps(dict(upstream=PIN,lean=version,workers=1,
        warningsAsErrors=True,modules=records,verifiedUTC=datetime.now(timezone.utc).isoformat()),indent=2)+"\n")
if __name__=="__main__":main()
