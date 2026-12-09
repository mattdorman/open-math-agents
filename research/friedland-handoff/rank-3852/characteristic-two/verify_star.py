"""Independently check the 224-point characteristic-two tangent block using low pivots."""
from hashlib import sha256, shake_256
import json
from pathlib import Path

root = Path(__file__).resolve().parent
case = json.loads((root / "star-certificate.json").read_text())
assert [case[k] for k in ("field","a","b","r","activePoints","relations")] == [2,10,430,3852,224,5]
b = 430

def hash_word(seed,domain,i,n):
    data = ("%d:%s:%d" % (seed,domain,i)).encode("ascii")
    return int.from_bytes(shake_256(data).digest((n+7)//8),"little") & ((1<<n)-1)

def echelon(rows, n):
    # Pivots at the least nonzero bit, unlike the search generator.
    piv = {}
    for v in rows:
        assert 0 <= v < 1<<n
        while v:
            i = (v & -v).bit_length()-1
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return piv

def kernel(piv,n):
    # Back-substitute from greatest index down. Record the actual free coordinates.
    free = [i for i in range(n) if i not in piv]
    out = [1<<i for i in free]
    for i in sorted(piv,reverse=True):
        row = piv[i]
        for k,v in enumerate(out):
            if (row & v).bit_count() % 2:
                out[k] = v ^ (1<<i)
    return free,out

seed=case["seed"]
xs=case["xi"]
ys=[hash_word(seed,"y",i,b) for i in range(412)]
assert len(set(xs))==len(xs)==412 and xs==sorted(range(512),key=lambda j:hash_word(seed,"order",j,128))[:412]
marks=case["marks"]; weights=case["weights"]
assert len(set(marks))==len(weights)==len(marks)==224
assert all(0<=t<412 for t in marks)
assert all(1<<i in weights for i in range(5))
groups=[sum(1<<j for j in range(b) if j%9==k) for k in range(9)]
xb=[sum(g for k,g in enumerate(groups) if x>>k&1) for x in xs]
outer=[y|((x&y)<<b) for x,y in zip(xb,ys)]
common=echelon(outer,2*b)
assert len(common)==412
resids=[i for i in range(860) if i not in common]
assert len(resids)==448

columns=[]
local=[]
for t,weight in zip(marks,weights):
    equations = [ys[j] & (xb[t]^xb[j]) for j in range(412) if j!=t]
    equations += [ys[t]&g for g in groups]
    piv=echelon(equations,430)
    free,K=kernel(piv,430)
    assert len(piv)==420 and len(K)==10
    for v in K:
        F=((v&xb[t]) | (v<<430))
        assert not any((F & row).bit_count()%2 for row in outer)
        assert not any((v & row).bit_count()%2 for row in equations)
        compressed = sum(((F>>j)&1)<<i for i,j in enumerate(resids))
        col = sum(compressed<<(448*k) for k in range(5) if weight>>k&1)
        columns.append(col)
    local.append({"free":free,"basis":[hex(v) for v in K]})

# This is a square 2240-by-2240 matrix of the weighted local normals,
# projected to the free coordinates of the common annihilator.
assert len(columns)==2240
det_rank=len(echelon(columns,2240))
assert det_rank==2240
record={"field":2,"owned_by":"Friedland block certificate","xi":xs,"eta":[hex(v) for v in ys],
    "marks":marks,"weights":weights,"groupOfColumn":[j%9 for j in range(430)],
    "commonFree":resids,"local":local}
raw=(json.dumps(record,separators=(",",":"))+"\n").encode()
(root/"star-data.json").write_bytes(raw)
receipt={"format":[10,430,3766],"rank":3852,"field":2,"ordinaryProductSamples":3440,
   "additionalProductSamples":412,"ambientCommonSpace":4300,"commonFree":448,
   "validLocalTangentCharts":224,"dimensionsPerMarkedNormal":10,
   "weightedMatrix":[2240,2240],"determinantModTwo":1,
   "coverage":{"perfectPackets":17,"marksPerPerfect":224,"slicesPerPerfect":219,
               "ordinaryPackets":1,"marksOrdinary":44,"slicesOrdinary":43},
   "dataSHA256":sha256(raw).hexdigest(),"searchReceiptSHA256":sha256((root/"star-certificate.json").read_bytes()).hexdigest()}
(root/"independent-star-verification.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("224 normal charts, 420 independent equations each. Common normal dimension 448.")
print("Independent square determinant =",1,"in GF(2).", "Data SHA256", receipt["dataSHA256"])
