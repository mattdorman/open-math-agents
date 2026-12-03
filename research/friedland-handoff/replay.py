"""Recompile the public proof sources against the pinned formal-conjectures checkout."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import subprocess
import tempfile

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path)
    parser.add_argument("--source",help="Replay one source filename from verification.json")
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    fc=args.checkout.resolve()
    record=json.loads((root/"verification.json").read_text())
    runs=record["runs"]
    if args.source:
        runs=[run for run in runs if run["source"]==args.source]
        if not runs:
            parser.error("Unknown proof source: "+args.source)
    commit=subprocess.check_output(["git","rev-parse","HEAD"],cwd=fc,text=True).strip()
    if commit!=record["originalCommit"]:
        raise SystemExit("Use the formal-conjectures commit in verification.json")
    ver=subprocess.check_output(["lake","env","lean","--version"],cwd=fc,text=True)
    if record["lean"] not in ver:
        raise SystemExit("Lean version differs from the recorded toolchain")
    with tempfile.TemporaryDirectory() as tmp:
        for run in runs:
            raw=(root/run["source"]).read_bytes()
            if sha256(raw).hexdigest()!=run["sourceSHA256"]:
                raise SystemExit("Source digest mismatch for "+run["source"])
            if run["appendForExactAudit"]:
                raw+=(root/run["appendForExactAudit"]).read_bytes()
            if sha256(raw).hexdigest()!=run["kernel"]["sha256"]:
                raise SystemExit("Audit digest mismatch")
            src=Path(tmp)/run["kernel"]["source"];src.write_bytes(raw)
            memory=run.get("leanMemoryMiB",14000)
            result=subprocess.run(["lake","env","lean","-j1",f"-M{memory}","-DElab.async=false",
                                   "-DwarningAsError=true",str(src)],cwd=fc,capture_output=True,text=True)
            if result.returncode:
                raise SystemExit(result.stdout+result.stderr)
            def normalized(text):
                return re.sub(r"\s+", " ", text).strip()
            if normalized(result.stdout)!=normalized("\n".join(run["readbacks"])):
                raise SystemExit("Axiom report differs for "+run["source"])
            print("Verified",run["source"],flush=True)
if __name__=="__main__":
    main()
