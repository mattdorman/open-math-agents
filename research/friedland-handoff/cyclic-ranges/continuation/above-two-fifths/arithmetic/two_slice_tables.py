"""Recompute both critical parameter tables and their two-period identities with integer arithmetic."""
from hashlib import sha256
from pathlib import Path
import csv,json
here=Path(__file__).resolve().parent
high1={0,1,2,24,48,49,72,73,74,96,97}
high2={0,1,2,3,4,24,25,26,27,48,49,50,51,52,72,73,74,75,76,77,96,97,98,99}
exceptions={1:{0,1,2,73,74,193,194},2:{0,1,2,3,4,75,76,77,195,196,197}}
def data(b,d):
    S=b+8
    C=43*S//5+d
    R=(10*b*C+S+C-1)//(S+C)
    H=max(0,9*max(0,b-1)+1-R)
    K=max(0,b-24*H)
    D=10*b-R
    J=max(0,C-8*S)
    M=max(0,R-8*D)
    return (b,C,R,H,K,S,D,J,M)

charges={1:high1,2:high2}
stats={}
cut={1:195,2:198}
with (here/'two-slice-residues.tsv').open('w') as fout:
    write=csv.writer(fout,delimiter='\t',lineterminator='\n')
    write.writerow(['shift','residue','firstCriticalMiddle','third','count','height','seedWidth','fullThird','fullMarks','partialThird','partialMarks','25partialThirdMinus24partialMarks'])
    for d in (1,2):
        seen=[]
        for b in range(120120):
            B,C,R,H,K,S,D,J,M=data(b,d)
            high=int(b%120 in charges[d])
            assert (C<=9*(b-1))==(b>=cut[d]) if b>=10 else True
            if R!=9*b-b//24+high:seen.append(b)
            if b<cut[d]:continue
            assert H==b//24-8-high and K==192+b%24+24*high
            assert b==24*H+K and 192<=K<=221 and R==215*H+9*K-8
            assert (D,J,M)==(S+H,3*S//5+d,15*H+K-72)
            assert R+D==10*b and C==8*S+J and R==8*D+M
            assert 25*J<=24*M+120 and H*M<=(M-J)*D and M>J
            assert (H<10)==(b<cut[d]+240)
            assert tuple(y-x for x,y in zip(data(b,d),data(b+240,d)))==(240,2064,2150,10,0,240,250,144,150)
        assert set(seen)==exceptions[d]
        ks=set();worst=-1000;where=[]
        for s in range(120):
            b=cut[d]+((s-cut[d])%120)
            B,C,R,H,K,S,D,J,M=data(b,d)
            write.writerow([d,s,B,C,R,H,K,S,D,J,M,25*J-24*M])
            ks.add(K)
            excess=25*J-24*M
            if excess>worst:worst,where=excess,[s]
            elif excess==worst:where.append(s)
        stats[d]={'criticalMiddle':cut[d],'exceptionalSmallWidths':seen,'actualSeedWidths':sorted(ks),'maximumPartialCharge':worst,'whereMaximumOccurs':where,'heightBelow10Inclusive':[cut[d],cut[d]+239]}
names=['RaisedTwoSliceCoordinates','RaisedTwoSliceUnbalanced']
def digest(f):return sha256(f.read_bytes()).hexdigest()
checks={}
for n in names:
    v=json.loads((here/(n+'.receipt.json')).read_text())
    assert v['exit']==0 and v['sourceSHA256']==digest(here/(n+'.lean')) and v['objectSHA256']==digest(here/(n+'.olean'))
    checks[n]=v
out={'pin':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','compiler':'4.33.1','perShiftIndependentSweep':[0,120119],'levels':stats,'modules':checks,'tableSHA256':digest(here/'two-slice-residues.tsv'),'priorManifestSHA256':digest(here/'verification.json')}
(here/'two-slice-verification.json').write_text(json.dumps(out,indent=2)+'\n')
print(digest(here/'two-slice-verification.json'),flush=True)
