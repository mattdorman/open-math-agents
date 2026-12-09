"""Independent exact GF(2) replay, working with least significant column pivots."""
from hashlib import sha256,shake_256
import json
from pathlib import Path
from time import monotonic

here=Path(__file__).resolve().parent
start=monotonic()
rec=json.loads((here/'certificate.json').read_text())
assert [rec[k] for k in ('a','b','N','r','H','D')]==[10,790,6862,7077,25,823]
A,B,D,H,R=10,790,823,25,7077
S=757
def word(t):
    raw=f"{rec['seed']}:eta:{t}".encode("ascii")
    return int.from_bytes(shake_256(raw).digest((B+7)//8),'little') & ((1<<B)-1)
def echelon(rows,n):
    piv={}
    for v in rows:
        assert 0<=v<1<<n
        while v:
            k=(v & -v).bit_length()-1
            if k not in piv:
                piv[k]=v;break
            v ^= piv[k]
    return piv
def kbase(piv,n):
    free=[j for j in range(n) if j not in piv]
    out=[1<<j for j in free]
    for j in sorted(piv,reverse=True):
        p=piv[j]
        for t,v in enumerate(out):
            if (p&v).bit_count()%2:
                out[t]=v^(1<<j)
    return out

X=rec['xi']
assert len(X)==S and all(0<=x<512 for x in X)
blocks=rec['blocks']
assert [(v['groups'],v['shared'],v['copies']) for v in blocks]==[(12,11,17),(11,10,1)]
Y=[word(t) for t in range(S)]
groups=[sum(1<<j for j in range(B) if j%9==g) for g in range(9)]
xx=[sum(g for k,g in enumerate(groups) if x>>k&1) for x in X]
outer=[y|((x&y)<<B) for x,y in zip(xx,Y)]
common=echelon(outer,2*B)
free=[j for j in range(2*B) if j not in common]
assert len(common)==S and len(free)==D
local_cache={}
def normal_at(t):
    if t in local_cache:return local_cache[t]

    constraints=[y&(x^xx[t]) for j,(x,y) in enumerate(zip(xx,Y)) if j!=t]
    constraints.extend(Y[t]&g for g in groups)
    pivots=echelon(constraints,B)
    assert len(pivots)==B-H==765
    normal=kbase(pivots,B)
    assert len(normal)==H
    compressed=[]
    for v in normal:
        F=(v<<B)|(v&xx[t])
        assert not any((F & z).bit_count()&1 for z in outer)
        assert not any((v & z).bit_count()&1 for z in constraints)
        small=sum(((F>>j)&1)<<i for i,j in enumerate(free))
        compressed.append(small)
    local_cache[t]=compressed
    return compressed

checks=[]
for z in blocks:
    I=z['marks'];W=z['weights'];U=z['groups'];K=U*32+z['shared']
    assert len(I)==len(set(I))==len(W)==K and all(0<=t<S and X.count(X[t])==1 for t in I)
    assert all(1<<i in W for i in range(U)) and all(0<w<1<<U for w in W)
    stack=[]
    for t,w in zip(I,W):
        for small in normal_at(t):stack.append(sum(small<<(k*D) for k in range(U) if w>>k&1))
    rank=len(echelon(stack,U*D))
    assert rank==H*K and len(stack)==rank
    checks.append(dict(relationRows=U,active=K,copies=z['copies'],rows=U*D,columns=K*H,rank=rank))
    print(checks[-1],round(monotonic()-start,2),'s',flush=True)
assert sum(z['copies']*z['active'] for z in checks)==R
assert sum(z['copies']*z['relationRows'] for z in checks)==215
assert sum(z['copies']*(z['active']-z['relationRows']) for z in checks)==6862
assert (R-1)*(A+B+6862-2)<A*B*6862<=R*(A+B+6862-2)
receipt=dict(format=[A,B,6862],genericRank=R,prime=2,coordinateSamples=8*B,extraSamples=S,
    commonNormalDimension=D,localNormals=len(local_cache),equationsPerNormal=B-H,normalDimension=H,packets=checks,
    certificateSHA256=sha256((here/'certificate.json').read_bytes()).hexdigest(),
    verifierSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),replaySeconds=round(monotonic()-start,3))
(here/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt,flush=True)
