"""Construct and test the two short binary packets at (10,790,6862)."""
from hashlib import shake_256
import json,sys,time
from pathlib import Path

A,B,R,N=10,790,7077,6862
H,D=25,823
PACKETS=[(12,11,17),(11,10,1)]
S=757
POOL=414

def word(seed,domain,i,bits):
    raw=f"{seed}:{domain}:{i}".encode("ascii")
    return int.from_bytes(shake_256(raw).digest((bits+7)//8),"little") & ((1<<bits)-1)

def add(piv,v):
    while v:
        k=v.bit_length()-1
        u=piv[k]
        if not u:
            piv[k]=v
            return True
        v^=u
    return False

def null(rows,n):
    piv=[0]*n
    for row in rows:add(piv,row)
    free=[k for k,p in enumerate(piv) if not p]
    out=[1<<k for k in free]
    for k,p in enumerate(piv):
        if p:
            for i,v in enumerate(out):
                if (v&p).bit_count()&1:out[i]=v^(1<<k)
    return free,out

def plan(seed):
    # The active left factors are pairwise distinct and occur exactly once.
    # Inactive factors can recur with independently chosen right coordinates.
    order=sorted(range(512),key=lambda j:word(seed,"perm",j,128))
    rest=order[POOL:]
    X=order[:POOL]+[rest[i%len(rest)] for i in range(S-POOL)]
    Y=[word(seed,"eta",j,B) for j in range(S)]
    assert all(X.count(x)==1 for x in X[:POOL])
    return X,Y

def build(seed):
    ts=time.monotonic()
    X,Y=plan(seed)
    cols=[sum(1<<j for j in range(k,B,9)) for k in range(9)]
    expanded=[sum(cols[k] for k in range(9) if x>>k&1) for x in X]
    piv=[0]*(2*B)
    for x,y in zip(expanded,Y):assert add(piv,y|((y&x)<<B))
    common=[k for k,p in enumerate(piv) if not p]
    assert len(common)==D
    good=[];hist={}
    for t in range(POOL):
        eq=[y & (x^expanded[t]) for x,y in zip(expanded,Y)]
        eq += [Y[t]&g for g in cols]
        free,Kt=null(eq,B)
        hist[len(Kt)]=hist.get(len(Kt),0)+1
        if len(Kt)==H:
            mats=[(v<<B)|(v&expanded[t]) for v in Kt]
            words=[sum(((F>>j)&1)<<i for i,j in enumerate(common)) for F in mats]
            good.append((t,words))
        if (t+1)%60==0:print("normal charts",t+1,hist,round(time.monotonic()-ts,2),"s",flush=True)
    return good,hist,X

def packet(seed,good,U,V,num):
    m=D//H; K=U*m+V
    assert len(good)>=K
    for att in range(num):
        marked=sorted(good,key=lambda z:word(seed,'mark'+str(U)+'-'+str(att),z[0],128))[:K]
        ws=[1<<i for i in range(U)]+[word(seed,'w'+str(U)+'-'+str(att),i,64)%((1<<U)-1)+1 for i in range(K-U)]
        W=[0]*K
        perm=sorted(range(K),key=lambda t:word(seed,'wp'+str(att),t,128))
        for i,t in enumerate(perm):W[t]=ws[i]
        piv=[0]*(U*D)
        for (t,vecs),w in zip(marked,W):
            for v in vecs:add(piv,sum(v<<(i*D) for i in range(U) if w>>i&1))
        rank=sum(bool(z) for z in piv)
        print("packet",U,V,"attempt",att,"rank",rank,"/",K*H,flush=True)
        if rank==K*H:
            return dict(groups=U,shared=V,marks=[t for t,_ in marked],weights=W,active=K,rank=rank,attempt=att)
    return None

def main():
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
    attempts=int(sys.argv[2]) if len(sys.argv)>2 else 5
    ts=time.monotonic()
    good,hist,X=build(seed)
    blocks=[]
    for u,v,k in PACKETS:
        block=packet(seed,good,u,v,attempts)
        if block is None:raise SystemExit(1)
        block['copies']=k;blocks.append(block)
    rec=dict(field=2,a=A,b=B,N=N,r=R,H=H,D=D,pool=POOL,
        seed=seed,xi=X,samples=S,etaRule='SHAKE256 little endian',blocks=blocks,
        localHistogram=hist,seconds=round(time.monotonic()-ts,3))
    (Path(__file__).resolve().parent/'certificate.json').write_text(json.dumps(rec,separators=(',',':'))+'\n')
    print("all packets passed in",rec['seconds'],"seconds",flush=True)
if __name__=='__main__':main()
