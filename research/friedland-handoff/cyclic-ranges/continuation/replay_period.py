"""Replay the checked disjoint tail and its optional 743 endpoint bridge."""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

import replay


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("previous", type=Path, nargs="?", default=replay.HERE.parent/"cache")
    parser.add_argument("certificates", type=Path, nargs="?", default=replay.HERE/"endpoints")
    parser.add_argument("--build", type=Path, default=replay.HERE/"cache")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--conditional", action="store_true", help="Check the tail and conditional bridge alone")
    parser.add_argument("--reuse-certified", action="store_true", help="Reuse independently audited local endpoint objects")
    args = parser.parse_args()
    args.checkout = args.checkout.resolve()
    args.previous = args.previous.resolve()
    args.certificates = args.certificates.resolve()
    args.build = args.build.resolve()
    args.lean = shutil.which(args.lean) or str(Path(args.lean).resolve())
    mode = "conditional" if args.conditional else "rounded"
    command = [sys.executable,"-B",str(replay.HERE/"replay.py"),str(args.checkout),str(args.previous),
               str(args.certificates),"--build",str(args.build),"--lean",args.lean,"--only",mode]
    if args.reuse_certified:
        command.append("--reuse-certified")
    subprocess.run(command, check=True)
    args.version = subprocess.check_output([args.lean,"--version"],text=True).strip()
    previous_path = args.build/("verification-"+mode+".json")
    previous = replay.read(previous_path)
    pins_file = replay.HERE/"period-inputs.json"
    pins = replay.read(pins_file)
    replay.need(pins["baseManifestSHA256"] == previous["inputManifestSHA256"], "The prior range release differs")
    objects = dict(previous["previousObjects"])
    objects.update({name: x["objectSHA256"] for name,x in previous["modules"].items()})
    lake = args.checkout/".lake"
    libraries = [args.build,args.previous,lake/"build/lib/lean",*sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env = {**os.environ, "LEAN_PATH":os.pathsep.join(map(str,libraries)), "LEAN_NUM_THREADS":"1"}
    names = ["FriedlandTo789"] if args.conditional else ["FriedlandTo789","Friedland743","FriedlandRounded789"]
    outputs = {}
    for name in names:
        replay.need(name in pins["modules"], name + " has no sealed source in this release")
        pin = pins["modules"][name]
        source = replay.HERE/(name+".lean")
        if pin["kind"] == "endpoint":
            source = args.certificates/(name+".lean")
            if not source.is_file():
                source = args.certificates/"743"/(name+".lean")
        replay.need(replay.digest(source) == pin["sha256"], "Source digest mismatch: "+name)
        imports = re.findall(r"^import (\S+)$",source.read_text(),re.M)
        deps = {dep:objects[dep] for dep in imports if dep in objects}
        if pin["kind"] == "endpoint":
            replay.need(imports == ["FriedlandCyclicBase"], "Incorrect foundation for 743")
        tail = "\n#print axioms "+pin["reports"][0]+"\n" if pin["kind"] == "endpoint" else ""
        if pin["kind"] == "endpoint" and args.reuse_certified:
            result = replay.checked_object(name,source,tail,pin,args,deps)
        else:
            result = replay.compile_module(name,source,tail,pin,args,env,deps)
        result.update({"source":source.name,"sourceSHA256":pin["sha256"],"version":args.version,
                       "dependencies":deps,"exit":0,"warningsAsErrors":True,
                       "reports":pin["reports"],"axioms":sorted(replay.AXIOMS)})
        objects[name] = result["objectSHA256"]
        replay.write(args.build/(name+".receipt.json"),result)
        outputs[name] = result
        print("Verified",name,flush=True)
    output = "verification-period-conditional.json" if args.conditional else "verification-period.json"
    replay.write(args.build/output,{"formalConjectures":replay.PINS["formalConjectures"],"version":args.version,
        "checkedUTC":replay.now(),"priorRangeReceiptSHA256":replay.digest(previous_path),
        "inputManifestSHA256":replay.digest(pins_file),"modules":outputs})


if __name__ == "__main__":
    try:
        main()
    except (ValueError,OSError,KeyError,RuntimeError) as error:
        sys.exit(str(error))
