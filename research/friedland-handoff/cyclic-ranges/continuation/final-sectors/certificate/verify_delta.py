"""Check the two added directions against covectors of the old 246-dimensional packet."""
from pathlib import Path
from hashlib import sha256,shake_256
import json

root=Path(__file__).resolve().parent
data=json.loads((root/'cap71-certificate.json').read_text())
start=data['ordinary']; assert len(start)==149
old=start[:-1]; promoted=start[-1]
X=data['xi'];B=data['betaXi'];assert len(X)==230 and len(B)==45
Y=[int.from_bytes(shake_256(f"{data['seed']}:y:{j}".encode()).digest(30),'little') for j in range(230)]
group=[sum(1<<j for j in range(k,240,9)) for k in range(9)]
def wide(x):return sum(m for k,m in enumerate(group) if x>>k&1)
def pivots(rows):
    p={}
    for x in rows:
        while x:
            c=(x & -x).bit_length()-1
            if c not in p:p[c]=x;break
            x^=p[c]
    return p
def basis(rows,n):
    pivot=pivots(rows)
    f=[j for j in range(n) if j not in pivot];v=[1<<k for k in f]
    for j,x in sorted(pivot.items(),reverse=True):
        for i,w in enumerate(v):
            if (x&w).bit_count()%2:v[i]=w^(1<<j)
    return f,v
sh=[wide(x) for x in X]
free,_=basis((y|((y&x)<<240) for y,x in zip(Y,sh)),480)
assert len(free)==250
def normal(x,t=None):
    sx=wide(x)
    rows=[y&(z^sx) for y,z in zip(Y,sh)]
    if t is not None:rows+= [Y[t]&g for g in group]
    _,bs=basis(rows,240);out=[]
    for v in bs:
        physical=(v<<240)|(sx&v)
        out.append(sum((physical>>c&1)<<i for i,c in enumerate(free)))
    return out
A0=[v for t in old[100:] for v in normal(X[t],t)]+[v for x in B[30:] for v in normal(x)]
V=normal(X[promoted],promoted)
assert len(pivots(A0))==246 and len(V)==2
_,L=basis(A0,250);assert len(L)==4
read={}
for code in range(16):
    w=0
    for i,q in enumerate(L):
        if code>>i&1:w^=q
    result=tuple((w&v).bit_count()%2 for v in V)
    read.setdefault(result,w)
duals=[read[t] for t in [(1,0),(0,1)]]
assert not any((w&v).bit_count()%2 for w in duals for v in A0)
assert [[(w&v).bit_count()%2 for v in V] for w in duals]==[[1,0],[0,1]]
answer={'promotedRawOrdinary':promoted,'oldGroupRank':246,'newGroupRank':len(pivots(A0+V)),
    'dualWords':[hex(v) for v in duals],'newNormalWords':[hex(v) for v in V],
    'pairedReadout':[[1,0],[0,1]],'annihilatedPriorColumns':len(A0)}
assert answer['newGroupRank']==248
for t in range(230):
    if t in start:continue
    V2=normal(X[t],t)
    if len(V2)==2 and len(pivots(A0+V+V2))==250:
        answer['optionalSecondPromotion']=t
        answer['saturatedGroupRank']=250
        break
(root/'delta-verification.json').write_text(json.dumps(answer,indent=2)+'\n')
print(answer)
