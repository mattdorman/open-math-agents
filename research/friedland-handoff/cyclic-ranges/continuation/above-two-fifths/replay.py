"""Check the raised-line arithmetic and finite bands from the pinned project and prior handoff objects."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return json.loads(path.read_text())


def digest(raw):
    return sha256(raw).hexdigest()


def reports(text):
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    return {name: set(value.replace("\n", " ").replace(" ", "").split(",")) if value.strip() else set()
            for name, value in found}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("build", type=Path)
    cli.add_argument("--lean", type=Path, required=True)
    cli.add_argument("--library", type=Path, action="append", default=[],
                     help="Directory containing previously checked prerequisite .olean files; repeat as needed.")
    cli.add_argument("--group", choices=("arithmetic", "finite", "both"), default="both")
    cli.add_argument("--sources-only", action="store_true")
    args = cli.parse_args()
    checkout = args.checkout.resolve()
    build = args.build.resolve()
    lean = args.lean.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if revision != PIN:
        raise SystemExit("Use the formal-conjectures checkout at " + PIN)
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if not re.search(r"\bversion 4\.33\.1(?:,|\s)", version):
        raise SystemExit("Use Lean 4.33.1")
    jobs = []
    if args.group in ("arithmetic", "both"):
        folder = ROOT / "arithmetic"
        regular = read(folder / "verification.json")
        two = read(folder / "two-slice-verification.json")
        for item in [*regular["modules"].values(), *two["modules"].values()]:
            src = folder / item["source"]
            receipt = read(src.with_suffix(".receipt.json"))
            jobs.append((src, item["sourceSHA256"], "", reports("\n".join(receipt["axioms"]))))
    if args.group in ("finite", "both"):
        folder = ROOT / "finite"
        rank = read(ROOT / "endpoints/Friedland578.verification.json")
        jobs.append((ROOT / "endpoints" / rank["source"], rank["sourceSHA256"], rank["auditAppend"],
                     {rank["theorem"]: set(rank["axioms"])}))
        checks = read(folder / "finite-manifest.json")
        for item in checks["files"]:
            jobs.append((folder / item["file"], item["sha256"], "",
                         {name: set(ax) for name, ax in item["axioms"].items()}))
    libraries = [build, *(p.resolve() for p in args.library), checkout / ".lake/build/lib/lean"]
    libraries.extend(sorted((checkout / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libraries)), "LEAN_NUM_THREADS": "1"}
    if not args.sources_only:
        build.mkdir(parents=True, exist_ok=True)
    for file, expected, extra, axioms in jobs:
        raw = file.read_bytes()
        if digest(raw) != expected or not all(a <= ALLOWED for a in axioms.values()):
            raise SystemExit("Invalid input for " + file.name)
        if args.sources_only:
            continue
        src = build / file.name
        if src.resolve() == file.resolve():
            raise SystemExit("Choose a separate build directory.")
        src.write_bytes(raw + extra.encode())
        result = subprocess.run([str(lean), "-j1", "-M14500", "-DElab.async=false",
                                 "-DwarningAsError=true", "-o", src.with_suffix(".olean").name, src.name],
                                cwd=build, env=env, capture_output=True, text=True)
        if result.returncode or reports(result.stdout) != axioms:
            raise SystemExit(result.stdout + result.stderr + "\nUnexpected replay for " + file.name)
        print("Verified", file.name, flush=True)
    if args.sources_only:
        print("Verified", len(jobs), "public module source digests.")


if __name__ == "__main__":
    main()
