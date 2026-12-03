"""Replay the shared foundation and any published endpoint receipts in an installed formal-conjectures checkout."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

def digest(raw):
    return sha256(raw).hexdigest()

def command(args, cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()

def replay():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('checkout',type=Path,help='formal-conjectures checkout with its pinned Mathlib cache')
    cli.add_argument('width',type=int,nargs='*',help='optional subset of available middle dimensions')
    cli.add_argument('--build-dir',type=Path,help='retain verified .olean files for importing the ranks together')
    args=cli.parse_args()
    directory=Path(__file__).resolve().parent
    fc=args.checkout.resolve()
    base=json.loads((directory/'FriedlandCyclicBase.verification.json').read_text())
    assert command(['git','rev-parse','HEAD'],fc)==base['pinnedFormalConjectures']
    lean=Path(command(['lake','env','lean','--print-prefix'],fc))/'bin/lean'
    assert '4.33.1' in command([str(lean),'--version'],fc)
    import_path=command(['lake','env','printenv','LEAN_PATH'],fc)
    # Convert any relative entries to absolute paths before changing cwd.
    search=[str((fc/p).resolve()) for p in map(Path,import_path.split(os.pathsep)) if str(p)]
    available=sorted(directory.glob('Friedland[0-9]*.verification.json'),
                     key=lambda p:int(p.name.split('.')[0].removeprefix('Friedland')))
    selected=[directory/f'Friedland{b}.verification.json' for b in args.width] if args.width else available
    if not selected:raise SystemExit('No verified case was selected')
    if args.build_dir is not None:
        args.build_dir.mkdir(parents=True,exist_ok=True)
    output=(tempfile.TemporaryDirectory(prefix='friedland-cyclic-replay-') if args.build_dir is None
            else nullcontext(args.build_dir.resolve()))
    with output as temp:
        stage=Path(temp)
        env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':os.pathsep.join([str(stage),*search])}
        def check(root,rec,thm):
            src=root/rec['source']; raw=src.read_bytes()
            assert digest(raw)==rec['sourceSHA256'] and rec['workers']==1 and rec['exit']==0
            blob=raw+rec['auditAppend'].encode()
            assert digest(blob)==rec['compilerInputSHA256']
            entry=stage/src.name;entry.write_bytes(blob)
            result=subprocess.run([str(lean),'-j1','-M14500','-DElab.async=false','-DwarningAsError=true',
                 '-o',src.stem+'.olean',src.name],cwd=stage,env=env,capture_output=True,text=True)
            if result.returncode:raise SystemExit(result.stdout+result.stderr)
            assert result.stdout.strip()==f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            print('Verified',thm,flush=True)
        check(directory,base,base['theoremReadback'])
        for receipt in selected:
            rec=json.loads(receipt.read_text())
            assert rec['foundationSHA256']==base['sourceSHA256'] and rec['onlyImport']==base['logicalModule']
            check(directory,rec,rec['theorem'])

if __name__=='__main__':replay()
