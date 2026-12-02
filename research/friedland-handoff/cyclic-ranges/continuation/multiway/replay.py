"""Replay the new multiway gluing through the byte-pinned, public period proof."""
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

folder = Path(__file__).resolve().parent
release = folder / "release"
prefix = "FriedlandTwoFifthsPropagation"
base_hash = "43e3cefbef7cb7c3cc29f8313b5f6f328b2ee799451a5612ea5836471d5b7e63"
pinned = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
new = ["FriedlandMultiway", "FriedlandMultiwayCofinite"]

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def prepare():
    release.mkdir(exist_ok=True)
    for name in new:
        raw = (folder / (name+".lean")).read_text()
        if name == new[0]:
            assert raw.count("import FriedlandPeriod120\n") == raw.count("from FriedlandPeriod120\n") == 1
            raw = raw.replace("import FriedlandPeriod120\n","import "+prefix+"\n")
            raw = raw.replace("from FriedlandPeriod120\n","from "+prefix+"\n")
        (release / (name+".lean")).write_text(raw)

def run_module(src, cache, lean, env):
    dst = cache / src.name
    dst.write_bytes(src.read_bytes())
    h = digest(dst)
    obj = dst.with_suffix(".olean")
    log = cache / (src.stem+".log")
    print("Checking", src.name, h, flush=True)
    start = monotonic()
    with log.open("w") as out:
        p = subprocess.Popen([str(lean), "-j1", "-M15000", "-DElab.async=false", "-DwarningAsError=true",
                              "-DmaxErrors=5", "-o", obj.name, dst.name],
                             cwd=cache, env=env, stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid,0)
        p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode:
        raise SystemExit(log.read_text()[-5100:])
    assert digest(dst) == h
    readbacks = {}
    for line in log.read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        assert match, line
        readbacks[match[1]] = match[2].split(", ") if match[2] else []
    assert list(readbacks) == re.findall(r"^#print axioms (.+)$",dst.read_text(),re.M)
    assert all(set(xs) <= {"propext","Classical.choice","Quot.sound"} for xs in readbacks.values())
    return {"source":src.name, "sha256":h, "bytes":src.stat().st_size, "seconds":round(monotonic()-start,2),
            "peakMiB":round(usage.ru_maxrss/(2**20 if sys.platform=="darwin" else 1024)), "exit":0,
            "oleanSHA256":digest(obj), "axiomReadbacks":readbacks}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base",type=Path,help="Path to the published FriedlandTwoFifthsPropagation.lean")
    parser.add_argument("--project",type=Path,help="Pinned formal-conjectures checkout")
    parser.add_argument("--lean",type=Path,help="Lean 4.33.1 binary")
    parser.add_argument("--prepare",action="store_true",help="Derive public sources from local authoring modules")
    parser.add_argument("--keep-cache",action="store_true",help="Keep verified .oleans beside this replay script")
    args = parser.parse_args()
    if args.prepare:
        prepare()
    oma = next((p for p in folder.parents if p.name==".oma"),None)
    if not args.project and not oma:
        raise SystemExit("Specify --project")
    project=(args.project or oma/"formal-conjectures").resolve()
    lean=args.lean or (oma/"elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" if oma else Path("lean"))
    base=args.base or folder.parents[2]/"first-column/gap-431/propagation"/(prefix+".lean")
    if not base.is_file() or digest(base) != base_hash:
        raise SystemExit("Supply --base pointing to the byte-pinned period proof")
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    assert "4.33.1" in version
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=project,text=True).strip()==pinned
    sources=[base]+[release/(name+".lean") for name in new]
    with tempfile.TemporaryDirectory(prefix="friedland-multiway-") as temp:
        cache=folder/"public-cache" if args.keep_cache else Path(temp)
        cache.mkdir(exist_ok=True)
        lake=project/".lake"
        libs=[cache,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
        env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,libs)),"LEAN_NUM_THREADS":"1"}
        modules=[run_module(path,cache,lean,env) for path in sources]
    assert "FriedlandMultiway.rank_by_width" in modules[-1]["axiomReadbacks"]
    assert all(25*(43*(24*d+8)//5)-24*215*d==1720 for d in (8,13,18))
    tally=0
    for s in range(120):
        b=120*4001+s
        c=43*(b+8)//5
        rank=-(-10*b*c//(b+c+8))
        positive=rank==9*b-b//24
        assert positive==(s not in (23,70,71,95))
        tally+=int(positive)
    assert tally==116
    receipt={"formalConjectures":pinned,"lean":version,"warningsAsErrors":True,"workers":1,
             "frozenBaseSHA256":base_hash,"modules":modules,"goodResidues":tally,
             "lowerChargeResidues":[23,70,71,95],"threshold":1200,
             "verifiedUTC":datetime.now(timezone.utc).isoformat()}
    (folder/"multiway-verification.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("Verified",modules[-1]["sha256"],flush=True)

if __name__=="__main__":
    main()
