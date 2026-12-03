"""Independently reconstruct how moving one gap changes the b=670 cyclic packet."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 verify_repair.py /path/to/verify_endpoints.cpp")
verifier = Path(sys.argv[1]).resolve()
source = verifier.read_text()
expected_sha = "bec6a916e76624659ad06a89dfe26a32a1d9889feabf78b931292aadd7647d92"
assert sha256(verifier.read_bytes()).hexdigest() == expected_sha
# Expose deficient ranks instead of rejecting the first input. The geometry,
# Echelon routine and construction of the projected matrix remain unchanged.
old = 'need(rank==h*v && minor!=0,"deficient shared minor");'
assert source.count(old) == 1
source = source.replace(old, 'need(rank<=h*v,"shared rank overflow");')
old = 'need(groups==q && points==r && normalRank==r*h,"global packet assembly");'
assert source.count(old) == 1
source = source.replace(old, 'need(groups==q && points==r,"packet schedule");')
old = '<<",\\"rows\\":"<<u*rem'
assert source.count(old) == 1
source = source.replace(old, '<<",\\"actualSharedRank\\":"<<rank'+old)
params = (here / "before-and-after.txt").read_bytes()
with tempfile.TemporaryDirectory(prefix="friedland-repair-") as tmp:
    cpp = Path(tmp)/"verify.cpp"
    executable = Path(tmp)/"verify"
    cpp.write_text(source)
    subprocess.run(["c++","-O2","-std=c++17",str(cpp),"-o",str(executable)],check=True)
    out = subprocess.check_output([str(executable)],input=params)
records = [json.loads(row) for row in out.splitlines()]
assert len(records) == 2
before, after = records
assert all(row["ordinaryRank"] == 680 for row in records)
assert before["blocks"][0]["actualSharedRank"] < 180
assert after["blocks"][0]["actualSharedRank"] == 180 and after["blocks"][0]["minor"] == 16046
assert after["blocks"][1]["actualSharedRank"] == 20 and after["globalNormalRank"] == 120040
def widths(row):
    return [[block["u"],block["v"],block["actualSharedRank"],block["columns"]] for block in row["blocks"]]
result=dict(shape=[10,670,5830],prime=30011,root=32,alphaLast=4439,
            originalVerifierSHA256=expected_sha,
            parameterSHA256=sha256(params).hexdigest(),
            ordinaryRank=[before["ordinaryRank"],after["ordinaryRank"]],
            before=widths(before),after=widths(after),
            beforeCoupledRank=before["globalNormalRank"],afterCoupledRank=after["globalNormalRank"],
            finalSquareMinor=after["blocks"][0]["minor"],
            changedExponents=[[275,2464,2463],[276,2473,2472]])
print(json.dumps(result,indent=2))
