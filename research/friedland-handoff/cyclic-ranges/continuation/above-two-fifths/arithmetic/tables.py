"""Reproduce the 120 base rows, all finite exceptions, and the generic band tests."""
from collections import Counter
from pathlib import Path
import csv

root=Path(__file__).resolve().parent
high={0,1,2,24,48,49,72,73,74,96,97}
low={23,70,71,95}
jump=high|low
exceptions={0,1,2,73,74,193,194}
extra_jumps=exceptions|{70,71}


def counts(b,d):
    S=b+8
    T=43*S//5
    return (10*b*(T+d)+S+T+d-1)//(S+T+d)


def profile(b):
    S=b+8
    s=b%120
    x=s%24
    e=(43*S)%5
    L=0 if s in low else (48*x+25*e)//125
    g=5*(L+1)-e
    boundary=0 if s in low else (384+g)*x//(25*g-48*x)
    return L,boundary,L+int(b<=boundary)


seen_cost=[]
seen_jumps=[]
anomalies=[]
bad_groups=[]
for b in range(120120):
    s=b%120; S=b+8; T=43*S//5; e=43*S%5; v=9*b-b//24
    old,new=counts(b,0),counts(b,1)
    if new!=v+int(s in high):seen_cost.append(b)
    if new-old!=int(s in jump):seen_jumps.append(b)
    assert new==v+int(s in high)-int(b in exceptions)
    assert new-old==int(s in jump and b not in extra_jumps)
    assert (T+1<=9*(b-1))==(b>=195) if b>=10 else True
    if b<195:continue
    assert new==counts(b+120,1)-1075
    H=9*(b-1)+1-new; K=b-24*H
    assert K==192+(s%24)+24*int(s in high) and 193<=K<=218
    D=S+H; J=3*S//5+1; M=15*H+K-72; u=M-J
    assert new==M+8*D and T+1==J+8*S and u>=1 and H*M<=u*D
    if u>H:bad_groups.append(b)
    L,t,band=profile(b)
    assert band==(old*(S+T)-10*b*T)//(10*b-old)
    assert counts(b,band)==old and counts(b,band+1)>old
    if band!=L:anomalies.append(b)
    for d in (1,2,5,11,71):
        g=5*d-e
        k=counts(b,d)-v
        for try_k in {k,max(0,k-1),k+1}:
            x=b%24+24*try_k
            assert (counts(b,d)<=v+try_k)==(max(0,25*g-48*x)*b<=(384+g)*x)
assert set(seen_cost)==exceptions and set(seen_jumps)==extra_jumps
assert len(anomalies)==114 and max(anomalies)==5317
assert len(bad_groups)==280 and max(bad_groups)==722

with (root/'residue-formulas.tsv').open('w') as sink:
    writer=csv.writer(sink,delimiter='\t',lineterminator='\n')
    writer.writerow(['residue','firstCriticalWidth','raisedThird','raisedCount','height','seedWidth','partialThird','partialMarks','partialRelations','highCharge','jumpFromOld','stableUpwardBand','lastPossibleExtraBandWidth'])
    bases=[]
    for s in range(120):
        b=240+s if s<75 else 120+s
        S=b+8;T=43*S//5;v=counts(b,1);H=9*(b-1)+1-v;K=b-24*H
        J=3*S//5+1;M=15*H+K-72
        L,t,_=profile(b)
        writer.writerow([s,b,T+1,v,H,K,J,M,M-J,int(s in high),int(s in jump),L,t])
        bases.append(b)
assert sorted(bases)==list(range(195,315))
print('120 affine rows, seven charge exceptions, nine jump exceptions, 114 transient old-band extensions, last b=5317.',flush=True)
