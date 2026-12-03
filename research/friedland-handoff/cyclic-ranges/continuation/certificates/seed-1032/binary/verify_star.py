"""Independent exact GF(2) replay, working with least significant column pivots."""
from hashlib import sha256,shake_256
import json
from pathlib import Path
from time import monotonic

here=Path(__file__).resolve().parent
start=monotonic()
rec=json.loads((here/'certificate.json').read_text())
assert [rec[k] for k in ('a','b','N','r','H','D','active','relations','blocks')]==[10,1032,8944,9245,35,1075,215,7,43]
A,B,D,H,R=10,1032,1075,35,9245
S=989
def word(t):
    raw=f"{rec['seed']}:eta:{t}".encode("ascii")
    return int.from_bytes(shake_256(raw).digest(129),'little')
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

X=rec['xi'];I=rec['marks'];W=rec['weights']
assert len(X)==S and all(0<=x<512 for x in X)
assert len(I)==len(set(I))==len(W)==215 and all(0<=t<S for t in I)
assert all(X.count(X[t])==1 for t in I) and all(1<<j in W for j in range(7))
Y=[word(t) for t in range(S)]
groups=[sum(1<<j for j in range(B) if j%9==g) for g in range(9)]
xx=[sum(g for k,g in enumerate(groups) if x>>k&1) for x in X]
outer=[y|((x&y)<<B) for x,y in zip(xx,Y)]
common=echelon(outer,2*B)
free=[j for j in range(2*B) if j not in common]
assert len(common)==S and len(free)==D
stack=[]
for ix,(t,w) in enumerate(zip(I,W)):
    constraints=[y&(x^xx[t]) for j,(x,y) in enumerate(zip(xx,Y)) if j!=t]
    constraints.extend(Y[t]&g for g in groups)
    pivots=echelon(constraints,B)
    assert len(pivots)==B-H==997
    normal=kbase(pivots,B)
    assert len(normal)==H
    for v in normal:
        F=(v<<B)|(v&xx[t])
        assert not any((F & z).bit_count()&1 for z in outer)
        assert not any((v & z).bit_count()&1 for z in constraints)
        small=sum(((F>>j)&1)<<i for i,j in enumerate(free))
        stack.append(sum(small<<(k*D) for k in range(7) if w>>k&1))
    if (ix+1)%72==0:print('independent normal charts',ix+1,round(monotonic()-start,2),'s',flush=True)
assert len(stack)==215*H==7*D==7525
rank=len(echelon(stack,len(stack)))
assert rank==7525 and 43*215==9245 and 43*208==8944 and 43*7==301
assert A*B*8944==R*(A+B+8944-2)
receipt=dict(format=[A,B,8944],genericRank=R,prime=2,coordinateSamples=8*B,extraSamples=S,
    commonNormalDimension=D,localNormals=len(I),equationsPerNormal=B-H,
    normalDimension=H,packetRank=rank,determinantModTwo=1,blocks=43,
    certificateSHA256=sha256((here/'certificate.json').read_bytes()).hexdigest(),
    verifierSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
    replaySeconds=round(monotonic()-start,3))
(here/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt,flush=True)
