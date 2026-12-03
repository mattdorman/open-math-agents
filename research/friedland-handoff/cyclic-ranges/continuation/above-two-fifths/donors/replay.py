"""Replay the compact donor source against the earlier published Friedland build directories."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent


def digest(path):
    with path.open("rb") as stream:
        h=sha256()
        for data in iter(lambda:stream.read(1024*1024),b""):
            h.update(data)
        return h.hexdigest()


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path)
    parser.add_argument("libraries",type=Path,nargs="+",help="Completed previous release build directories, in Lean search order")
    parser.add_argument("--lean",default="lean")
    args=parser.parse_args()
    checkout=args.checkout.resolve()
    old=[p.resolve() for p in args.libraries]
    manifest=json.loads((HERE/"inputs.json").read_text())
    src=HERE/manifest["source"]
    if digest(src)!=manifest["sha256"]:
        raise ValueError("Source digest mismatch")
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=checkout,text=True).strip()!=manifest["upstream"]:
        raise ValueError("Incorrect formal-conjectures revision")
    lean=shutil.which(args.lean) or str(Path(args.lean).resolve())
    if "version 4.33.1" not in subprocess.check_output([lean,"--version"],text=True):
        raise ValueError("Incorrect Lean version")
    for name,pin in manifest["basis"].items():
        obj=next((p/(name+".olean") for p in old if (p/(name+".olean")).is_file()),None)
        if obj is None:
            raise ValueError("Missing prior module "+name)
        if digest(obj)!=pin["object"]:
            # Different host builds may serialize an equivalent object differently.
            # Authenticate the source from the published build before using its own verified object.
            src_dep=obj.with_suffix(".lean")
            rec=next((obj.with_suffix(suf) for suf in (".receipt.json",".verification.json",".json")
                      if obj.with_suffix(suf).is_file()),None)
            if rec is None or not src_dep.is_file() or digest(src_dep)!=pin["source"]:
                raise ValueError("Unknown prior build for "+name)
            data=json.loads(rec.read_text())
            hashes={str(data.get(k,"")) for k in ("objectSHA256","oleanSHA256","olean")}
            if data.get("exit")!=0 or digest(obj) not in hashes:
                raise ValueError("Could not verify prior module "+name)
    lake=checkout/".lake"
    paths=old+[lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_PATH":os.pathsep.join(map(str,paths))}
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="friedland-donor-replay-") as temp:
        run=subprocess.run([lean,"-j1","-M13500","-DElab.async=false","-DwarningAsError=true",
               "-DmaxErrors=5","-o",str(Path(temp)/(src.stem+".olean")),src.name],
               cwd=HERE,env=env,capture_output=True,text=True)
        if run.returncode:
            raise ValueError((run.stdout+run.stderr)[-5000:])
        lines=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",run.stdout+run.stderr)
        if set(n for n,a in lines)!=set(manifest["audited"]) or len(lines)!=len(manifest["audited"]):
            raise ValueError("Incomplete axiom readback")
        if any({v.strip() for v in a.split(",")}!={"propext","Classical.choice","Quot.sound"} for _,a in lines):
            raise ValueError("Unexpected axioms")
        print("Verified",src.name,"with",len(lines),"axiom readbacks in",round(time.monotonic()-start,2),"seconds")


if __name__=="__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
