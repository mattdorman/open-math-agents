"""Prepare and check the rational all-width addendum against the frozen public proof."""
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
base_name="FriedlandTwoFifthsPropagation"
base_hash="43e3cefbef7cb7c3cc29f8313b5f6f328b2ee799451a5612ea5836471d5b7e63"
base_object="29fcad4aae9c627bcfb8dfb16136048288a7fcc0bbed8889d4611a673db7a9ca"
commit="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
out=folder/"FriedlandRationalLines.lean"
parts=["FriedlandRationalMultiway","FriedlandRationalSteps","RationalFamilySeeds","FriedlandRationalAllWidths"]

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def prepare():
    intro="""/-! # Cofinite generic tensor ranks along rational-offset lines

For a positive rational offset p/h take h≥3, a=pd and d≥5. Write L=hd-1,
q=h(a-1)-p and c=floor(q(b+a-2)/h). Once b≥L(a+1)+hL(a-2)(a-3):

* If p≥h, the complex generic rank at EVERY middle dimension b is
  (a-1)b-floor(b/L). This equals the parameter count. See
  FriedlandRationalMultiway.all_large_unit_offsets.
* More generally, if h+4≤a, that charge gives a spanning tangent at
  every b. The actual generic rank lies between the ceiling of the
  parameter count and one above it. A strict two-remainder test
  certifies equality; see exact_of_rounding and cofinite_window.

Two aligned donor phases give consecutive period increments. A full
initial interval and the elementary numerical-semigroup argument
propagate to all middle widths past the displayed bound. -/"""
    lines=["import "+base_name,intro]
    assertions=[]
    inputs={}
    for module in parts:
        path=folder/(module+".lean")
        rec=json.loads(path.with_suffix(".json").read_text())
        assert rec["exit"]==0 and rec["sha256"]==sha(path)
        inputs[path.name]=rec["sha256"]
        text=path.read_text()
        assertions.extend(re.findall(r"^#print axioms (.+)$",text,re.M))
        body="\n".join(row.replace("/-!","/-") for row in text.splitlines()
                       if not row.startswith(("import ","#print axioms "))).strip()
        lines.append(body)
    lines.append("\n".join("#print axioms "+name for name in assertions))
    out.write_text("\n\n".join(lines)+"\n")
    return inputs

def compile_one(source,cwd,lean,env):
    prog=cwd/source.name
    if prog.resolve()!=source.resolve():
        prog.write_bytes(source.read_bytes())
    obj=prog.with_suffix(".olean")
    log=folder/("public-"+prog.stem+".log")
    since=monotonic()
    print("Checking",prog.name,sha(prog),flush=True)
    with log.open("w") as output:
        p=subprocess.Popen([str(lean),"-j1","-M15000","-DElab.async=false","-DwarningAsError=true",
                            "-DmaxErrors=5","-o",obj.name,prog.name],cwd=cwd,env=env,
                           stdout=output,stderr=subprocess.STDOUT)
        _,status,usage=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(status)
    if p.returncode:
        raise SystemExit(log.read_text()[-5500:])
    verdicts={}
    for line in log.read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
        assert match,line
        verdicts[match[1]]=match[2].split(", ") if match[2] else []
    assert list(verdicts)==re.findall(r"^#print axioms (.+)$",prog.read_text(),re.M)
    assert all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in verdicts.values())
    return {"source":prog.name,"sha256":sha(prog),"bytes":prog.stat().st_size,
            "oleanSHA256":sha(obj),"exit":0,"seconds":round(monotonic()-since,2),
            "peakMiB":round(usage.ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)),
            "axiomReadbacks":verdicts}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project",type=Path,help="Prepared formal-conjectures checkout")
    parser.add_argument("--lean",type=Path,help="Pinned Lean 4.33.1 binary")
    parser.add_argument("--base",type=Path,help="Published frozen FriedlandTwoFifthsPropagation.lean")
    parser.add_argument("--verified-cache",type=Path,help="Reuse only the byte-pinned, previously replayed frozen olean")
    parser.add_argument("--prepare",action="store_true",help="Assemble the addendum from its authoring modules")
    parser.add_argument("--keep-cache",action="store_true",help="Keep compiled outputs for further local checks")
    args=parser.parse_args()
    inputs=prepare() if args.prepare else None
    oma=next((p for p in folder.parents if p.name==".oma"),None)
    if not args.project and not oma:
        raise SystemExit("Specify --project and --base")
    project=(args.project or oma/"formal-conjectures").resolve()
    lean=args.lean or (oma/"elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" if oma else Path("lean"))
    base=args.base or folder.parents[2]/"first-column/gap-431/propagation"/(base_name+".lean")
    assert base.name==base_name+".lean" and sha(base)==base_hash
    head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=project,text=True).strip()
    ver=subprocess.check_output([str(lean),"--version"],text=True).strip()
    assert head==commit and "4.33.1" in ver
    src=out.read_text()
    code=re.sub(r"/-.*?-/|--[^\n]*"," ",src,flags=re.S)
    assert re.findall(r"^import (.+)$",code,re.M)==[base_name]
    assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b|^axiom\s",code,re.M)
    with tempfile.TemporaryDirectory(prefix="friedland-rational-") as temp:
        cwd=folder/"public-cache" if args.keep_cache else Path(temp)
        cwd.mkdir(exist_ok=True)
        lake=project/".lake"
        libs=[cwd]
        if args.verified_cache:
            cached=args.verified_cache/(base_name+".olean")
            assert sha(cached)==base_object
            libs.append(args.verified_cache.resolve())
        libs.extend([lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))])
        env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,libs)),"LEAN_NUM_THREADS":"1"}
        if args.verified_cache:
            # If a fresh earlier replay wrote its own copy in the retained output directory,
            # require the same verified object before it can shadow the supplied cache.
            local=cwd/(base_name+".olean")
            assert not local.exists() or sha(local)==base_object
            base_rec={"source":base.name,"sha256":base_hash,"oleanSHA256":base_object,
                      "provenance":"Verified public-base object reused by SHA-256"}
        else:
            base_rec=compile_one(base,cwd,lean,env)
        result=compile_one(out,cwd,lean,env)
    assert "FriedlandRationalMultiway.all_large_unit_offsets" in result["axiomReadbacks"]
    assert "FriedlandRationalMultiway.sample_four_thirds" in result["axiomReadbacks"]
    data={"pinnedUpstream":commit,"lean":ver,"workers":1,"warningsAsErrors":True,
          "base":base_rec,"result":result,"assembly":inputs,"verifiedUTC":datetime.now(timezone.utc).isoformat()}
    (folder/"rational-lines-verification.json").write_text(json.dumps(data,indent=2)+"\n")
    print("Verified",result["source"],result["sha256"],result["seconds"],flush=True)

if __name__=="__main__":
    main()
