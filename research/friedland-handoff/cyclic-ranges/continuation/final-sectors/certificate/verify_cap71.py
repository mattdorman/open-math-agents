"""Independently reconstruct, verify and export the second-period binary mixed cap."""
from pathlib import Path
from hashlib import shake_256,sha256
import json,time

d=Path(__file__).resolve().parent
rec=json.loads((d/'cap71-certificate.json').read_text())
assert rec['aug']==[10,240,191,149,0,45,2001] and rec['field']==2
ts=time.monotonic()
B=240;S=230;O=149;E=45;D=250
seed=rec['seed'];ids=rec['ordinary'];assert len(set(ids))==len(ids)==O
order=ids+[t for t in range(S) if t not in set(ids)]
xi=[rec['xi'][i] for i in order]
eta=[int.from_bytes(shake_256(f"{seed}:y:{i}".encode()).digest(30),'little') for i in order]
bx=rec['betaXi'];assert len(set(xi+bx))==S+E and len(bx)==E
W=rec['weights'];assert W==[1]*50+[2]*50+[4]*49+[1]*15+[2]*15+[4]*15

def echelon(rows,n):
    out={}
    for v in rows:
        assert 0<=v<1<<n
        while v:
            ix=(v&-v).bit_length()-1
            if ix in out:v^=out[ix]
            else:out[ix]=v;break
    return out

def null(piv,n):
    free=[j for j in range(n) if j not in piv]
    vec=[1<<j for j in free]
    for j,row in sorted(piv.items(),reverse=True):
        for k,x in enumerate(vec):
            if (x&row).bit_count()%2:vec[k]^=1<<j
    return free,vec

groups=[sum(1<<j for j in range(g,B,9)) for g in range(9)]
def expand(v):return sum(w for k,w in enumerate(groups) if v>>k&1)
expanded=list(map(expand,xi))
tags=xi[:O]+bx; tagExpanded=list(map(expand,tags))
outer=[v | ((v&x)<<B) for x,v in zip(expanded,eta)]
common=echelon(outer,480)
assert len(common)==S
commonFree=[j for j in range(480) if j not in common]
assert len(commonFree)==250
localFree=[]; basis=[];columns=[];globalX=[0]*9;globalW=[0]*3;localRanks=[]
for t in range(O+E):
    eq=[y & (tagExpanded[t]^x) for y,x in zip(eta,expanded)]
    if t<O:eq.extend(y&eta[t] for y in groups)
    piv=echelon(eq,B);f,K=null(piv,B)
    assert len(f)==(2 if t<O else 10)
    assert len(echelon([*eq,*(1<<j for j in f)],240))==240
    localFree.extend(f);localRanks.append(len(piv))
    for j,v in enumerate(K):
        cidx=len(basis)
        basis.append(v)
        assert [(v>>k)&1 for k in f]==[int(i==j) for i in range(len(f))]
        assert not any((v&row).bit_count()%2 for row in eq)
        F=(v<<B)|(v&tagExpanded[t])
        assert not any((F&row).bit_count()%2 for row in outer)
        projected=sum(((F>>j)&1)<<i for i,j in enumerate(commonFree))
        for k in range(3):globalW[k]|=((W[t]>>k)&1)<<cidx
        for k in range(9):globalX[k]|=((tags[t]>>k)&1)<<cidx
        columns.append(sum(projected<<(D*k) for k in range(3) if W[t]>>k&1))
assert len(columns)==748
rank=len(echelon(columns,750));assert rank==748
colpack=[sum(((v>>j)&1)<<k for k,v in enumerate(basis)) for j in range(240)]
expected=[]
for w in range(3):
    for loc in commonFree:
        j=loc%240
        row=colpack[j]&globalW[w]
        if loc<240:row&=globalX[j%9]
        expected.append(row)
assert len(echelon(expected,748))==748
for i,row in enumerate(expected):
    assert all((row>>k&1)==(v>>i&1) for k,v in enumerate(columns))

tables={'xi':xi,'eta':eta,'betaXi':bx,'sampleExpanded':expanded,'extraExpanded':tagExpanded[149:],
        'groups':groups,'commonFree':commonFree,'freePos':localFree,'basis':basis,'column':colpack,
        'weights':globalW,'charMask':globalX}

def table(name,items):
    chunks=[items[j:j+20] for j in range(0,len(items),20)]
    lines=[f'private def {name}Page{i} : Array ℕ := #['+','.join(map(hex,c))+']' for i,c in enumerate(chunks)]
    lines += [f'private def {name}Pages : Array (Array ℕ) := #['+','.join(f'{name}Page{i}' for i in range(len(chunks)))+']',
             f'def {name} (i : ℕ) : ℕ := (({name}Pages[i/20]?).getD #[])[i%20]?.getD 0']
    return '\n'.join(lines)
text="""import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! The exact binary rows of the 149-ordinary shared sector cap. -/

namespace FriedlandSector71Data

"""+'\n\n'.join(table(k,items) for k,items in tables.items())+"""

def groupIndex (t : ℕ) : ℕ :=
  if t < 50 then 0 else if t < 100 then 1 else if t < 149 then 2
  else if t < 164 then 0 else if t < 179 then 1 else 2

def position (t l : ℕ) : ℕ := if t<149 then 2*t+l else 298+10*(t-149)+l
def dimension (t : ℕ) : ℕ := if t<149 then 2 else 10
def tagExpanded (t : ℕ) : ℕ := if t<149 then sampleExpanded t else extraExpanded (t-149)
def tagXi (t : ℕ) : ℕ := if t<149 then xi t else betaXi (t-149)
def numEq (t : ℕ) : ℕ := if t<149 then 239 else 230
def localRow (t i : ℕ) : ℕ :=
  if i<230 then eta i &&& (sampleExpanded i ^^^ tagExpanded t)
  else if i<numEq t then eta t &&& groups (i-230)
  else if i<numEq t+dimension t then 2^(freePos (position t (i-numEq t)))
  else 0

def globalRow (i : ℕ) : ℕ :=
  let loc:=commonFree (i%250)
  let base:=column (loc%240) &&& weights (i/250)
  if loc<240 then base &&& charMask (loc%9) else base

end FriedlandSector71Data
"""
(d/'Sector71Data.lean').write_text(text)
record=dict(format=[10,240,191],ordinary=149,alpha=0,beta=45,gamma=2001,field=2,
            coordinateSamples=1920,additionalSamples=230,commonNormalDimension=250,
            ordinaryNormals=149,ordinaryDimension=2,betaNormals=45,betaDimension=10,
            weightedRows=750,weightedColumns=748,weightedRank=rank,
            independentSeconds=round(time.monotonic()-ts,3),
            inputSHA256=sha256((d/'cap71-certificate.json').read_bytes()).hexdigest(),
            tableSHA256=sha256(text.encode()).hexdigest())
(d/'cap71-verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(record)
