"""Replay the exact-sector and four-family theorems with the pinned original tensor-rank library."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from time import monotonic

HERE=Path(__file__).resolve().parent
PINNED="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
IMPORT="import FormalConjectures.Arxiv.«0805.3777».TensorRank"
ALLOWED={"propext","Classical.choice","Quot.sound"}
WRAPPERS = {
    "Friedland430Wrapped": ("Friedland430.lean","Case430","b933e2e9e9acd52ad7b26857efaa63abeff9a99a73fb67a2bf2250596a55c116"),
    "Friedland431Wrapped": ("Friedland431.lean","Case431","4923998df1a414d450dfd200df14a90d0443e021f3d1a6803c327d8e1c334cdc"),
}

def digest(path):
    h=sha256()
    with path.open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""):
            h.update(block)
    return h.hexdigest()

def get_sources(handoff):
    continuation=handoff/"cyclic-ranges/continuation"
    periodic=handoff/"cyclic-ranges/propagation/FriedlandTwoFifthsPropagation.lean"
    donors=continuation/"multiway/release"
    cases=continuation/"endpoints"
    files=[("FriedlandTwoFifthsPropagation",periodic,None),
        ("FriedlandMultiway",donors/"FriedlandMultiway.lean",None),
        ("FriedlandMultiwayCofinite",donors/"FriedlandMultiwayCofinite.lean",None),
        ("FriedlandCyclicBase",cases/"FriedlandCyclicBase.lean",None)]
    for name,(filename,namespace,_) in WRAPPERS.items():
        files.append((name,handoff/filename,namespace))
    for b in [670,671,695,743,1032]:
        name="Friedland"+str(b)
        files.append((name,cases/(name+".lean"),None))
    for name in ["FriedlandSeedCover","FriedlandAffineRemainder","FriedlandAllHighClasses","FriedlandExactSectors"]:
        files.append((name,HERE/(name+".lean"),None))
    return files

def wrap_source(text,module,namespace):
    if namespace is None:
        return text
    if not text.startswith(IMPORT+"\n"):
        raise ValueError("Unexpected TensorRank import in "+module)
    end=text.index("-/",text.index("/-!"))+2
    return text[:end]+"\n\nnamespace "+namespace+text[end:]+"\nend "+namespace+"\n"

def replay():
    p=ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("handoff",type=Path)
    p.add_argument("build",type=Path)
    p.add_argument("--lean",type=Path,required=True)
    args=p.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks")
    fc,handoff,build,lean=[v.resolve() for v in (args.checkout,args.handoff,args.build,args.lean)]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=fc,text=True).strip()==PINNED
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    assert "4.33.1" in version
    manifest=json.loads((HERE/"verification.json").read_text())["modules"]
    files=get_sources(handoff)
    assert list(manifest)==[name for name,_,_ in files]
    build.mkdir(parents=True,exist_ok=True)
    lake=fc/".lake"
    roots=[build,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,roots)),"LEAN_NUM_THREADS":"1"}
    completed={}
    for name,path,namespace in files:
        expected=manifest[name]
        raw=path.read_bytes()
        assert sha256(raw).hexdigest()==expected["sourceSHA256"],str(path)
        source=wrap_source(raw.decode(),name,namespace)
        present=set(re.findall(r"^#print axioms (\S+)$",source,flags=re.M))
        for label in expected["readbacks"]:
            if label not in present:
                source+="\n#print axioms "+label+"\n"
        src=build/(name+".lean");obj=src.with_suffix(".olean");log=src.with_suffix(".log")
        cache=src.with_suffix(".receipt.json")
        input_sha=sha256(source.encode()).hexdigest()
        dependencies={module:completed[module] for module in re.findall(r"^import (\S+)$",source,re.M) if module in completed}
        if cache.exists() and src.exists() and obj.exists():
            old=json.loads(cache.read_text())
            if (old.get("exit")==0 and old.get("inputSHA256")==input_sha==digest(src)
                and old.get("objectSHA256")==digest(obj) and old.get("upstream")==PINNED
                and old.get("compiler")==version and old.get("dependencies")==dependencies):
                completed[name]=old["objectSHA256"]
                print("Using checked",name,flush=True)
                continue
        src.write_text(source)
        start=monotonic()
        with log.open("w") as stream:
            run=subprocess.run([str(lean),"-j1","-M15500","-DElab.async=false","-DwarningAsError=true",
                "-o",obj.name,src.name],cwd=build,env=env,stdout=stream,stderr=subprocess.STDOUT)
        output=log.read_text()
        if run.returncode:
            raise SystemExit(output[-5000:])
        ax=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output))
        for thm in expected["readbacks"]:
            if thm in ax:
                assert set(ax[thm].split(", ")) <= ALLOWED,thm
            else:
                assert "'"+thm+"' does not depend on any axioms" in output,thm
        assert "sorryAx" not in output
        completed[name]=digest(obj)
        rec=dict(inputSHA256=input_sha,objectSHA256=completed[name],dependencies=dependencies,
            upstream=PINNED,compiler=version,exit=0,seconds=round(monotonic()-start,2),
            verifiedUTC=datetime.now(timezone.utc).isoformat())
        cache.write_text(json.dumps(rec,indent=2)+"\n")
        print("Verified",name,rec["seconds"],"s",flush=True)
if __name__=="__main__":
    replay()
