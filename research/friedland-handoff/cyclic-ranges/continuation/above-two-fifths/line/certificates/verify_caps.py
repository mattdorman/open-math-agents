"""Independently verify the 28 binary stars and produce the Lean point and kernel tables."""
from argparse import ArgumentParser
from contextlib import ExitStack
from hashlib import sha256, shake_256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, content):
    raw = content.encode()
    if path.is_file() and path.read_bytes() == raw:
        return
    tmp = path.with_suffix(path.suffix + ".writing")
    tmp.write_bytes(raw)
    tmp.replace(path)


def save_json(path, value):
    save(path, json.dumps(value, separators=(",",":"))+"\n")


def low_pivots(words, n):
    bank = {}
    for w in words:
        assert w >= 0 and w.bit_length() <= n
        while w:
            j = (w & -w).bit_length() - 1
            old = bank.get(j)
            if old is None:
                bank[j] = w
                break
            w ^= old
    return bank


def nullspace(rows, n):
    piv = low_pivots(rows, n)
    f = [j for j in range(n) if j not in piv]
    basis = [1<<j for j in f]
    for j,w in sorted(piv.items(),reverse=True):
        for k,col in enumerate(basis):
            if (col&w).bit_count() % 2:
                basis[k] ^= 1<<j
    return f,basis


def table(name, values):
    size = 16
    chunks = [values[i:i+size] for i in range(0,len(values),size)]
    lines = [f"private def {name}Part{i} : Array ℕ := #[" + ",".join(map(hex,chunk)) + "]"
             for i,chunk in enumerate(chunks)]
    lines.append(f"private def {name}Parts : Array (Array ℕ) := #["+
                 ",".join(f"{name}Part{i}" for i in range(len(chunks)))+"]")
    lines.append(f"def {name} (i : ℕ) : ℕ := (({name}Parts[i/{size}]?).getD #[])[i%{size}]?.getD 0")
    return "\n".join(lines)


def local_rows(t, tag):
    b,s,o,h0,h1 = (t[n] for n in ("b","S","o","hO","hE"))
    ord_tag = tag < o
    expanded = t["sampleExpanded"][tag] if ord_tag else t["extraExpanded"][tag-o]
    out = [y & (x ^ expanded) for y,x in zip(t["eta"],t["sampleExpanded"],strict=True)]
    if ord_tag:
        out += [t["eta"][tag] & g for g in t["groups"]]
    offset = tag*h0 if ord_tag else o*h0 + (tag-o)*h1
    out += [1<<p for p in t["freePos"][offset:offset+(h0 if ord_tag else h1)]]
    count = max(s+9+h0, s+h1)
    assert len(out)<=count
    return out+[0]*(count-len(out))


def global_rows(t):
    b = t["b"]
    rows = []
    for weight in t["weights"]:
        for p in t["commonFree"]:
            j = p % b
            row = t["column"][j] & weight
            rows.append(row & t["charMask"][j%9] if p < b else row)
    return rows


def flatten(common,case):
    o,e,w = case["o"],case["e"],case["w"]
    hO,hE=common["hO"],common["hE"]
    start = common["ordinaryMax"]*hO
    length = o*hO
    mask0 = (1<<length)-1
    mask1 = (1<<(e*hE))-1
    def trim(word):
        return (word&mask0) | (((word>>start)&mask1)<<length)
    t = {**common,**case}
    for name in ("freePos","basis"):
        t[name] = common[name][:length]+common[name][start:start+e*hE]
    for name in ("column","charMask"):
        t[name] = [trim(x) for x in common[name]]
    for name in ("betaXi","extraExpanded"):
        t[name] = common[name][:e]
    return t


def load_fixture(tables_dir, case_id):
    directory=Path(tables_dir)
    case=json.loads((directory/(case_id+".json")).read_text())
    prefix = case_id.split("j", 1)[0]
    return flatten(json.loads((directory/f"{prefix}family-{case['j']}.json").read_text()),case)


def emit_family(directory,name,A):
    names=("xi","eta","betaXi","sampleExpanded","extraExpanded","groups","commonFree",
           "freePos","basis","column","charMask")
    text="import FriedlandPacketData\n\n/-! Shared binary normal coordinates for one family of raised-ray mixed caps. -/\n\nnamespace "+name+"\n\n"
    text+="\n\n".join(table(q,A[q]) for q in names)
    start=A["ordinaryMax"]*A["hO"]
    text+=f"""

/-- Lift a local basis index to the shared ordinary and beta arrays. -/
def basisIndex (ordinary : ℕ) (i : ℕ) : ℕ := if i<ordinary then i else {start}+(i-ordinary)

/-- Keep exactly the requested prefix in each of the two packed column families. -/
def restrictWord (ordinary beta : ℕ) (v : ℕ) : ℕ :=
  v % (2^ordinary) ||| (((v >>> {start}) % (2^beta)) <<< ordinary)

end {name}
"""
    src=directory/(name+".lean");save(src,text);return src


def emit_fixture(directory,name,f,common,case):
    b,s,D,hO,hE=(common[k] for k in ("b","S","D","hO","hE"))
    o,e,w=(case[k] for k in ("o","e","w"))
    text=f"import {f}\n\n/-! The selected points and binary relation weights of the {case['id']} mixed cap. -/\n\nnamespace {name}\n\n"
    text+=table("tagWeight",case["tagWeight"])+"\n\n"+table("weights",case["weights"])
    text+=f"""

def chart : FriedlandPacketChart.Data where
  b := {b}
  S := {s}
  o := {o}
  e := {e}
  w := {w}
  hO := {hO}
  hE := {hE}
  D := {D}
  bpos := by decide
  Dpos := by decide
  sample := Fin.castLEEmb (by decide)
  xi := {f}.xi
  eta := {f}.eta
  betaXi := {f}.betaXi
  sampleExpanded := {f}.sampleExpanded
  extraExpanded := {f}.extraExpanded
  groups := {f}.groups
  commonFree := {f}.commonFree
  freePos := fun i => {f}.freePos ({f}.basisIndex {o*hO} i)
  basis := fun i => {f}.basis ({f}.basisIndex {o*hO} i)
  column := fun j => {f}.restrictWord {o*hO} {e*hE} ({f}.column j)
  charMask := fun k => {f}.restrictWord {o*hO} {e*hE} ({f}.charMask k)
  tagWeight := tagWeight
  weights := weights

end {name}
"""
    src=directory/(name+".lean");save(src,text);return src


def verify_family(j, inputs, data, tables, delta=1):
    prefix="" if delta==1 else f"d{delta}-"
    family_module=f"RaisedFiniteCap{'' if delta==1 else 'D'+str(delta)}J{j}"
    source=inputs/f"{prefix}family-{j}.json"; srec=json.loads(source.read_text())
    receipts=[json.loads((inputs/f"{prefix}j{j}-a{i}.json").read_text()) for i in range(1,j+1)]
    b,s,D,hO,hE=(srec[k] for k in ("b","s","D","normalOrd","normalBeta"))
    assert b==24*(j+8)+delta and D==2*b-s and hO==j and hE==j+8
    order=srec['sampleOrder']; assert sorted(order)==list(range(s))
    xi=[srec['rawXi'][i] for i in order];assert all(0<=x<512 for x in xi)
    seed=srec['seed']
    eta=[int.from_bytes(shake_256(f"friedland-mixed-v1:{j}:{seed}:y:{i}".encode()).digest((b+7)//8),'little') % (1<<b) for i in order]
    omax=max(r["aug"][3] for r in receipts)
    beta=max((r["betaXi"] for r in receipts),key=len)
    assert len(set(beta))==len(beta) and not set(beta).intersection(xi)
    assert all(xi.count(x)==1 for x in xi[:omax])
    masks=[sum(1<<t for t in range(k,b,9)) for k in range(9)]
    def expand(x):
        return sum(masks[k] for k in range(9) if x&(1<<k))
    sx=[expand(x) for x in xi];ex=[expand(x) for x in beta]
    raw_outer=[(v|((v&x)<<b)) for v,x in zip(eta,sx)]
    outer=low_pivots(raw_outer,2*b);assert len(outer)==s
    free=[i for i in range(2*b) if i not in outer]
    assert len(free)==D
    pos=[];basis=[];projected=[];tag_bits=[]
    for t,(raw,xx) in enumerate(zip(xi[:omax]+beta,sx[:omax]+ex)):
        ord_tag=t<omax
        rows=[v&(x^xx) for v,x in zip(eta,sx)]
        if ord_tag:
            rows.extend(eta[t]&k for k in masks)
        f,K=nullspace(rows,b)
        assert len(K)==(hO if ord_tag else hE)
        assert len(low_pivots([*rows,*(1<<k for k in f)],b))==b
        for i,v in enumerate(K):
            assert all(((v>>k)&1)==int(i==q) for q,k in enumerate(f))
            assert not any((v&row).bit_count()%2 for row in rows)
            physical=(v<<b)|(v&xx)
            assert not any((physical&row).bit_count()%2 for row in raw_outer)
            projected.append(sum((physical>>k&1)<<q for q,k in enumerate(free)))
            tag_bits.append(raw)
        pos.extend(f);basis.extend(K)
    columns=[sum((v>>k&1)<<q for q,v in enumerate(basis)) for k in range(b)]
    chars=[sum((v>>k&1)<<q for q,v in enumerate(tag_bits)) for k in range(9)]
    A={"j":j,"b":b,"S":s,"D":D,"hO":hO,"hE":hE,"ordinaryMax":omax,"extraMax":len(beta),
       "xi":xi,"eta":eta,"betaXi":beta,"sampleExpanded":sx,"extraExpanded":ex,
       "groups":masks,"commonFree":free,"freePos":pos,"basis":basis,"column":columns,"charMask":chars}
    data.mkdir(parents=True,exist_ok=True);tables.mkdir(parents=True,exist_ok=True)
    common_table=tables/f'{prefix}family-{j}.json';save_json(common_table,A)
    shared_lean=emit_family(data,family_module,A)
    manifest=[]
    for rec in receipts:
        a,B,c,o,alpha,e,gamma=rec["aug"];w=rec["relations"];name=rec['id'];i=int(name.split('-a')[1])
        assert rec['commonSHA256']==fingerprint(source)
        assert rec['ordinary']==list(range(o)) and rec['betaXi']==beta[:e]
        assert a==10 and B==b and alpha==0 and 8*b+s==o+gamma and w==o+e-c
        n=o*hO+e*hE; g=w*D
        assert n==g==rec['rank']
        tags=rec['weights'];assert len(tags)==o+e and all(1<=v<(1<<w) for v in tags)
        fullw=[weight for t,weight in enumerate(tags) for _ in range(hO if t<o else hE)]
        weighted=[sum((v>>k&1)<<q for q,v in enumerate(fullw)) for k in range(w)]
        C={"id":name,"j":j,"aug":rec['aug'],"o":o,"e":e,"w":w,"cols":n,
           "tagWeight":tags,"weights":weighted}
        real=flatten(A,C)
        G=global_rows(real);assert len(G)==g and len(low_pivots(G,n))==n
        P=projected[:o*hO]+projected[omax*hO:omax*hO+e*hE]
        direct=[sum(v<<(D*k) for k in range(w) if pattern>>k&1) for v,pattern in zip(P,fullw,strict=True)]
        assert len(low_pivots(direct,g))==n
        # The row- and column-oriented reconstructions agree as individual bits.
        for ix,row in enumerate(G):
            bit=1<<ix
            assert row==sum(1<<col for col,v in enumerate(direct) if v&bit)
        out=tables/(name+'.json');save_json(out,C)
        src=emit_fixture(data,f"{family_module}A{i}",family_module,A,C)
        manifest.append({'id':name,'aug':rec['aug'],'input':fingerprint(inputs/(name+'.json')),
                         'localRows':s+9+hO,'localCols':b,'charts':o+e,'globalRows':g,'globalCols':n,
                         'globalRank':n,'sharedTableSHA256':fingerprint(common_table),
                         'tableSHA256':fingerprint(out),'lean':src.name,'leanSHA256':fingerprint(src)})
        print(name,'independent full rank',n,flush=True)
    return {'j':j,'familyInputSHA256':fingerprint(source),'familySource':shared_lean.name,
            'familySourceSHA256':fingerprint(shared_lean),'witnesses':manifest}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,default=HERE/'inputs')
    p.add_argument('--compact',type=Path,help='Use a single bundled point-and-weight certificate')
    p.add_argument('--data',type=Path,default=HERE/'data')
    p.add_argument('--tables',type=Path,default=HERE/'tables')
    p.add_argument('--family',nargs='+',type=int)
    p.add_argument('--delta',type=int,default=1)
    args=p.parse_args()
    with ExitStack() as stack:
        inputs = args.inputs
        if args.compact is not None:
            archive = json.loads(args.compact.read_text())
            assert archive['schema']==1 and archive['field']==2
            inputs = Path(stack.enter_context(TemporaryDirectory(prefix='finite-cap-inputs-')))
            for name, item in (archive['families'] | archive['fixtures']).items():
                assert re.fullmatch(r'(?:d[0-9]+-)?(?:family-[0-9]+|j[0-9]+-a[0-9]+)\.json',name)
                save_json(inputs/name,item)
        families=args.family or [j for j in range(1,8) if args.delta==1 or
                                  (inputs/f'd{args.delta}-family-{j}.json').is_file()]
        assert families
        result=[verify_family(j,inputs,args.data,args.tables,args.delta) for j in families]
    manifest='verified-families.json' if args.delta==1 else f'verified-delta-{args.delta}.json'
    save_json(args.tables/manifest,result)
    print('Independently verified',sum(len(r['witnesses']) for r in result),'finite stars',flush=True)


if __name__=='__main__':
    main()
