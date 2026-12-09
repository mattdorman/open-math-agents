"""Find small exact mixed-width gluing certificates on the fixed two-fifths line."""
from functools import lru_cache


def third(b):
    return 43*(b+8)//5


def charge(b):
    return 9*b-b//24


def expected(b):
    c=third(b)
    return (10*b*c+b+c+7)//(b+c+8)


def seed(b):
    c,r=third(b),charge(b)
    H=9*(b-1)+1-r
    S=b+8
    if not (b>=11 and b<=c<=r and H>=0):
        return False
    count=expected(b)==r
    if H==0 or (H==1 and 10*b*c<=(S+c)*r) or (H==2 and count):
        return True
    if H>=2 and 5*H<=S and r<=(r-c)*(1+S//H):
        return True
    if H>=3 and 10+2*H<=b+1:
        rem=S%H
        if count and (r-c)*max(0,rem-7)<=r*(S+c)-10*b*c:
            return True
        if 10*b*c<=(S+c)*r and rem+3<=10:
            return True
    return False


@lru_cache(None)
def partition_cost(b,c,z):
    # A row pays at most eight extra fibres. For uniform repeated strips plus
    # one tail, use the best integer capacity per chosen strip size.
    saved=b//24
    excess=z-c
    if excess<0:return None
    if not saved:return (1,0)
    for k in range(1,9):
        whole,tail=divmod(excess,k)
        width= b*k//saved
        capacity=whole*width+b*tail//saved
        if c<=capacity:return k,width
    return None


def solve(last=1199):
    known={}
    for b in range(192,last+1):
        if seed(b):
            known[b]=None
            continue
        need_r=charge(b)
        nodes=[]
        for n in known:
            if n%24>b%24:continue
            cross=partition_cost(n,third(b)-third(n),need_r-charge(n))
            if cross:nodes.append(n)
        # First compatible set of parts with no carries in the charge.
        paths={(0,0):()}
        for subtotal in range(b):
            for residue in range(b%24+1):
                old=paths.get((subtotal,residue))
                if old is None:continue
                for n in nodes:
                    cost=subtotal+n;rem=residue+n%24
                    if cost>b or rem>b%24:continue
                    if (cost,rem) not in paths:paths[cost,rem]=old+(n,)
        parts=paths.get((b,b%24))
        if parts:known[b]=parts
    return known

if __name__=="__main__":
    known=solve()
    print('uncovered:',[b for b in range(193,1200) if b not in known])
    for n in [817,842,889,937,1032,1057,1082,1177]:
        print(n,known.get(n,'missing'))
