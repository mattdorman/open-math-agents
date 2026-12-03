"""Search an exact coordinate-star certificate for Aug(10,240,190;148,0,45,2002)."""
from hashlib import shake_256
import json,sys,time
from pathlib import Path
B=240
S=230
R=148
Q=45

def word(seed,kind,i,bits):
    dig=shake_256(f"{seed}:{kind}:{i}".encode("ascii")).digest((bits+7)//8)
    return int.from_bytes(dig,"little")% (1<<bits)
def add(piv,w):
    while w:
        j=w.bit_length()-1
        if not piv[j]:
            piv[j]=w
            return True
        w^=piv[j]
    return False
def ker(rows,n):
    piv=[0]*n
    for row in rows:add(piv,row)
    free=[j for j,x in enumerate(piv) if not x]
    K=[1<<j for j in free]
    for j,x in enumerate(piv):
        if x:
            for k,v in enumerate(K):
                if (x&v).bit_count()&1:K[k]=v^(1<<j)
    return K
def solve(seed):
    start=time.monotonic()
    allx=sorted(range(512),key=lambda i:word(seed,'xi-order',i,128))
    Y=[word(seed,'y',i,B) for i in range(S)]
    groups=[sum(1<<j for j in range(k,B,9)) for k in range(9)]
    xs=[sum(z for k,z in enumerate(groups) if x>>k&1) for x in allx]
    outer=[y|((x&y)<<B) for x,y in zip(xs,Y)]
    p=[0]*(2*B)
    if not all(add(p,v) for v in outer):return
    common=[j for j,x in enumerate(p) if not x]
    assert len(common)==250
    def normal(t,active):
        eq=[y&(xs[j]^xs[t]) for j,y in enumerate(Y) if j!=t]
        if active:eq.extend(Y[t]&g for g in groups)
        K=ker(eq,B)
        if len(K)!=(2 if active else 10):return
        out=[]
        for v in K:
            F=(v<<B)|(v&xs[t])
            assert not any((F & y).bit_count()&1 for y in outer)
            out.append(sum(((F>>j)&1)<<i for i,j in enumerate(common)))
        return out
    ordinary=[]; paid=[]
    for t in range(S+80):
        a=t<S
        K=normal(t,a)
        if K is not None:
            (ordinary if a else paid).append((t,K))
    print("seed",seed,"available",len(ordinary),len(paid),"need",R,Q,flush=True)
    if len(ordinary)<R or len(paid)<Q:return
    for att in range(70):
        chosen=sorted(ordinary,key=lambda o:word(seed,'o'+str(att),o[0],128))[:R]
        extra=sorted(paid,key=lambda o:word(seed,'e'+str(att),o[0],128))[:Q]
        os=[0]*50+[1]*50+[2]*48; es=[0]*15+[1]*15+[2]*15
        if att<35:
            weights=[1<<x for x in os+es]
        else:
            weights=[1,2,4]+[1+word(seed,'w'+str(att),i,128)%7 for i in range(R+Q-3)]
        piv=[0]*750
        for w,(t,K) in zip(weights,chosen+extra):
            for v in K:add(piv,sum(v<<(k*250) for k in range(3) if w>>k&1))
        rank=sum(bool(z) for z in piv)
        if att<5 or rank==746:print('attempt',att,'weighted rank',rank,flush=True)
        if rank==746:
            rec=dict(field=2,aug=[10,240,190,148,0,45,2002],seed=seed,attempt=att,
               xi=allx[:S],ordinary=[t for t,_ in chosen],betaXi=[allx[t] for t,_ in extra],
               weights=weights,rank=rank,samples=S,seconds=round(time.monotonic()-start,3))
            print('VERIFIED search',rank,rec['seconds'],flush=True)
            return rec
if __name__=='__main__':
    for seed in range(1,8):
        rec=solve(seed)
        if rec:
            (Path(__file__).resolve().parent/'cap2-certificate.json').write_text(json.dumps(rec,separators=(',',':'))+'\n')
            break
    else:raise SystemExit(1)
