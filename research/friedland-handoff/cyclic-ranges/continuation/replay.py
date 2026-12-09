"""Replay the finite Friedland range extensions using their published prerequisites."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "inputs.json").read_text())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROUNDED = (670, 671, 695)
TOP = (520, 521, 522, 523, 524)


def digest(path):
    with path.open("rb") as stream:
        result = sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
        return result.hexdigest()


def need(truth, message):
    if not truth:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text())


def now():
    return datetime.now(timezone.utc).isoformat()


def write(path, data):
    tmp = path.with_name(path.name + ".writing")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)


def verify_previous(folder):
    outputs = {}
    for name, source_hash in PINS["previousSources"].items():
        proof = read(folder / (name + ".receipt.json"))
        obj = folder / (name + ".olean")
        need(proof["exit"] == 0 and proof["sourceSHA256"] == source_hash, "Prior proof source differs: " + name)
        outputs[name] = digest(obj)
        need(outputs[name] == proof["objectSHA256"], "Prior object differs: " + name)
    for name in outputs:
        metadata = read(folder / (name + ".receipt.json"))
        for dependency, expected in metadata.get("dependencies", {}).items():
            need(outputs.get(dependency) == expected, "Prior dependency mismatch: " + name + " / " + dependency)
    return outputs


def checked_object(name, source, tail, pin, args, dependencies):
    receipt_name = "foundation-verification.json" if pin["kind"] == "foundation" else "rank-verification.json"
    receipt_path = source.with_suffix(".verification.json")
    if not receipt_path.is_file():
        receipt_path = source.parent / receipt_name
    proof = read(receipt_path)
    obj = source.with_suffix(".olean")
    need(proof["exit"] == 0 and proof["sourceSHA256"] == pin["sha256"], "Uncertified endpoint " + name)
    need(proof["pinnedFormalConjectures"] == PINS["formalConjectures"] and proof["warningsAsErrors"], name)
    need(proof["logicalModule"] == name and set(proof["axioms"]) == AXIOMS, "Incorrect theorem receipt " + name)
    need(proof["auditAppend"] == tail and proof["compilerInputSHA256"] ==
         sha256(source.read_bytes() + tail.encode()).hexdigest(), "Audited input differs for " + name)
    if pin["kind"] == "endpoint":
        need(proof["theorem"] == name + ".rank" and
             proof["foundationObjectSHA256"] == dependencies["FriedlandCyclicBase"], "Foundation differs for " + name)
    object_hash = digest(obj)
    need(proof["objectSHA256"] == object_hash, "Bad object digest for " + name)
    target = args.build / (name + ".olean")
    if not target.exists() or digest(target) != object_hash:
        temporary = target.with_name(target.name + ".linking")
        shutil.copyfile(obj, temporary)
        temporary.replace(target)
    return {"objectSHA256": object_hash, "compilerInputSHA256": proof["compilerInputSHA256"],
            "underlyingReceiptSHA256": digest(receipt_path),
            "seconds": proof["seconds"], "peakMiB": proof["peakMiB"], "usedCertifiedObject": True}


def compile_module(name, source, tail, pin, args, env, dependencies):
    text = source.read_bytes() + tail.encode()
    input_hash = sha256(text).hexdigest()
    stage = args.build / (name + ".lean")
    obj = stage.with_suffix(".olean")
    receipt = stage.with_suffix(".receipt.json")
    if obj.exists() and receipt.exists():
        old = read(receipt)
        if (old.get("exit") == 0 and not old.get("usedCertifiedObject")
                and old.get("compilerInputSHA256") == input_hash and old.get("version") == args.version
                and old.get("dependencies") == dependencies and old.get("objectSHA256") == digest(obj)):
            return old
    stage.write_bytes(text)
    begin = time.monotonic()
    log = args.build / (name + ".log")
    with log.open("w") as out:
        proc = subprocess.Popen([args.lean, "-j1", "-M14500", "-DElab.async=false", "-DwarningAsError=true",
            "-DmaxErrors=6", "-o", str(obj), stage.name], cwd=args.build, env=env, stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise RuntimeError(log.read_text()[-4000:])
    lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log.read_text(), flags=re.M)
    need({n for n, _ in lines} == set(pin["reports"]) and len(lines) == len(pin["reports"]), "Incomplete axiom report for "+name)
    for _, axioms in lines:
        need({x.strip() for x in axioms.split(",")} == AXIOMS, "Unexpected axioms for " + name)
    return {"objectSHA256": digest(obj), "compilerInputSHA256": input_hash, "usedCertifiedObject": False,
            "seconds": round(time.monotonic()-begin, 2),
            "peakMiB": round(usage.ru_maxrss / (1024**2 if sys.platform == "darwin" else 1024))}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Built formal-conjectures checkout at the pinned commit")
    parser.add_argument("previous", type=Path, nargs="?", default=HERE.parent/"cache",
                        help="Previous cyclic-ranges replay build with FriedlandFiveTops, default ../cache")
    parser.add_argument("certificates", type=Path, nargs="?", default=HERE/"endpoints",
                        help="Cyclic foundation and eight modular endpoint sources, default ./endpoints")
    parser.add_argument("--lean", default="lean", help="Pinned Lean executable")
    parser.add_argument("--build", type=Path, default=HERE / "cache")
    parser.add_argument("--only", choices=("conditional","rounded","plateaus","all"), default="all")
    parser.add_argument("--reuse-certified", action="store_true", help="Use checked local endpoint objects and their receipts")
    args = parser.parse_args()
    args.lean = shutil.which(args.lean) or str(Path(args.lean).resolve())
    args.checkout = args.checkout.resolve()
    args.previous = args.previous.resolve()
    args.certificates = args.certificates.resolve()
    args.build = args.build.resolve()
    need(args.build not in {HERE, args.certificates, args.previous}, "Use a separate build directory")
    args.build.mkdir(parents=True, exist_ok=True)
    need(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=args.checkout, text=True).strip() ==
         PINS["formalConjectures"], "Incorrect formal-conjectures commit")
    args.version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    need("version " + PINS["version"] in args.version, "Incorrect Lean version")
    previous_objects = verify_previous(args.previous)
    for name, expected in previous_objects.items():
        duplicate = args.build / (name + ".olean")
        need(not duplicate.exists() or digest(duplicate) == expected, "A stale build object shadows " + name)
    objects = dict(previous_objects)
    lake = args.checkout / ".lake"
    libs = [args.build, args.previous, lake/"build/lib/lean", *sorted((lake/"packages").glob("*/.lake/build/lib/lean"))]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libs)), "LEAN_NUM_THREADS":"1"}
    modules = []
    if args.only != "conditional":
        modules.append("FriedlandCyclicBase")
    modules.append("FriedlandRangeExtension")
    if args.only in {"rounded","all"}:
        modules.extend(["Friedland"+str(b) for b in ROUNDED] + ["FriedlandRounded742"])
    if args.only in {"plateaus","all"}:
        modules.extend(["Friedland"+str(b) for b in TOP] + ["FriedlandPlateaus536"])
    outcomes = {}
    for name in modules:
        pin = PINS["modules"][name]
        folder = HERE if pin["kind"] == "range" else args.certificates
        if pin["kind"] == "foundation" and not (folder / (name+".lean")).is_file() and (HERE / (name+".lean")).is_file():
            folder = HERE
        if pin["kind"] == "endpoint" and not (folder / (name+".lean")).is_file():
            folder = folder / name.removeprefix("Friedland")
        source = folder / (name + ".lean")
        need(source.is_file() and digest(source) == pin["sha256"], "Incorrect or missing source: " + str(source))
        imports = re.findall(r"^import ([\w.«»]+)$", source.read_text(), re.M)
        dependencies = {dep:objects[dep] for dep in imports if dep in objects}
        if pin["kind"] == "endpoint":
            need(imports == ["FriedlandCyclicBase"], name + " does not use the common foundation")
        tail = "" if pin["kind"] == "range" else "\n#print axioms " + pin["reports"][0] + "\n"
        if args.reuse_certified and pin["kind"] != "range":
            result = checked_object(name, source, tail, pin, args, dependencies)
        else:
            result = compile_module(name, source, tail, pin, args, env, dependencies)
        objects[name] = result["objectSHA256"]
        result.update({"source":source.name, "sourceSHA256":pin["sha256"], "version":args.version,
            "dependencies":dependencies, "exit":0, "warningsAsErrors":True,
            "reports":pin["reports"], "axioms":sorted(AXIOMS)})
        write(args.build / (name+".receipt.json"), result)
        outcomes[name] = result
        print("Verified",name,flush=True)
    write(args.build / ("verification-"+args.only+".json"), {"formalConjectures":PINS["formalConjectures"],
        "version":args.version, "checkedUTC":now(), "previousObjects":previous_objects,
        "modules":outcomes, "inputManifestSHA256":digest(HERE/"inputs.json")})


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, RuntimeError) as error:
        sys.exit(str(error))
