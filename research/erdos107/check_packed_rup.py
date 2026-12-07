"""Round-trip a published proof and exercise malformed RUP1 records.

Pass --lean with a Lean executable and a LEAN_PATH containing PackedRup.olean
to replay the real four-part proof and test rejection of damaged proof files.
"""

from argparse import ArgumentParser
import json
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory

from packed_rup import MAGIC, additions, pack, pack_file, unpack_file
from packed_rup_replay import check_packed_proof


def rejects(action):
    try:
        action()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError('malformed proof was accepted')


def verify_python(folder, reference):
    data = json.loads(reference.read_bytes())
    original = data['lrat']
    real = folder/'prior.rup'
    parts, _, steps = pack_file(reference, real, chunk_bytes=4000)
    assert len(parts) == 4 and steps == 318
    lines = data['cnf'].splitlines()
    records = [[int(value) for value in line.split()] for line in lines[1:] if line.strip()]
    assert len(records) == int(lines[0].split()[-1]) and all(r[-1] == 0 for r in records)
    assert check_packed_proof([r[:-1] for r in records], real) == steps
    text = folder/'replayed.lrat'
    unpack_file(real, text)
    assert text.read_bytes() == original.encode()
    (folder/'prior.json').write_text(json.dumps({'cnf':data['cnf']}))
    (folder/'tiny.json').write_text(json.dumps({'cnf':'p cnf 1 2\n1 0\n-1 0\n'}))
    good = folder/'tiny.rup'
    pack(['3 0 1 2 0'], good, 2)
    raw = good.read_bytes()
    # Header, input-clause count, zero literals, two hints, and their ZigZag differences.
    assert raw == b'RUP1\x01\x02\x00\x02\x03\x02'
    assert list(additions(good)) == [(3, [], [1,2])]
    bad = {
        'truncated': raw[:-1],
        'trailing': raw+b'\x00',
        'overlong': MAGIC+b'\x01\x82\x00'+raw[6:],
        'overflow': MAGIC+b'\x01'+b'\x80'*9+raw[6:],
        'wrong-hint-id': raw[:-1]+b'\x04',
        'unmarked-final': raw[:4]+b'\x00'+raw[5:],
    }
    for stem, content in bad.items():
        path = folder/(stem+'.rup')
        path.write_bytes(content)
        rejects(lambda: list(additions(path)))
    # A well-encoded, in-range hint sequence can still be mathematically wrong.
    pack(['3 0 1 1 0'], folder/'invalid-hint.rup',2)
    assert list(additions(folder/'invalid-hint.rup')) == [(3, [], [1,1])]
    assert check_packed_proof([[1], [-1]], good) == 1
    try:
        check_packed_proof([[1], [-1]], folder/'invalid-hint.rup')
    except AssertionError:
        pass
    else:
        raise AssertionError('invalid unit deduction was accepted')
    (folder/'reordered.rup').write_bytes(parts[1].read_bytes())
    saved = parts[1].read_bytes()
    parts[1].unlink()
    rejects(lambda: list(additions(real)))
    parts[1].write_bytes(saved)
    for trace in (['4 0 1 2 0'], ['3 1 0 1 0'], ['3 0 -1 2 0'], ['3 0 4 0'],
                  ['3 0 1 2 0','4 0 1 2 0'], ['3 d 1 0']):
        rejects(lambda: pack(trace, good, 2))
        assert good.read_bytes() == raw
    # Replacing the four-part output with a one-part copy removes the retired parts.
    obsolete = folder/'retired.rup'
    previous, _, _ = pack_file(reference,obsolete,chunk_bytes=4000)
    pack(['3 0 1 2 0'],obsolete,2)
    assert all(not path.exists() for path in previous[1:])


def verify_kernel(folder, executable):
    cases = (
        ('tiny.json','invalid-hint.rup','invalid unit-propagation deduction 3'),
        ('tiny.json','truncated.rup','packed RUP clause 3 in part 0: invalid hint count'),
        ('tiny.json','trailing.rup','empty clause before the end of the final part'),
        ('prior.json','reordered.rup','packed RUP part 0: part starts at the wrong clause ID'),
    )
    lines = [
        'import PackedRup', '/-! Check the published proof and damaged RUP1 controls. -/',
        'set_option maxRecDepth 120000', 'set_option maxHeartbeats 0', 'set_option Elab.async false',
        'namespace E107PackedReplay', 'verify_packed_rup "prior.json" proof "prior.rup"',
        '#print axioms certificate', 'end E107PackedReplay',
    ]
    for index,(source,proof,error) in enumerate(cases):
        lines += [f'namespace E107PackedDamage{index}',f'/-- error: {error} -/', '#guard_msgs in',
                  f'verify_packed_rup "{source}" proof "{proof}"', f'end E107PackedDamage{index}']
    (folder/'Replay.lean').write_text('\n'.join(lines)+'\n')
    lean = which(executable)
    if lean is None:
        raise FileNotFoundError(executable)
    result = subprocess.run([Path(lean).resolve(),'-j1','Replay.lean'],cwd=folder,text=True,capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode or 'warning:' in output or 'sorryAx' in output or 'error:' in output:
        raise ValueError(output)
    assert "'E107PackedReplay.certificate' depends on axioms: [propext]" in output


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--reference',type=Path,default=Path(__file__).with_name('wedge_insertion.json'))
    parser.add_argument('--lean',help='run the packed verifier with this Lean executable')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        verify_python(folder,args.reference)
        print('Round-tripped 318 published deductions over four parts and rejected malformed encodings.')
        if args.lean:
            verify_kernel(folder,args.lean)
            print('The kernel checked the published empty clause and rejected all four corruption controls.')


if __name__ == '__main__':
    main()
