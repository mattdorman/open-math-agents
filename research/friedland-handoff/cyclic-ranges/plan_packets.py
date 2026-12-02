"""Plan small cyclic packet checks on the a=10, 2/5 Friedland line.

A plan specifies the matrices to test. A full-rank certificate is still required.
"""
import argparse


def ceiling(n, d):
    return (n+d-1)//d


def marked_fit(a, b, r, c, h):
    """Decide the integer Fits inequalities for this orientation."""
    if h < 3:
        return False
    s = a+b-2
    residue = s % h
    m = 1+s//h
    q = r-c
    if q <= 0:
        return False
    for denominator in range(1,(b-1)//2+1):
        extra = max(0,ceiling(denominator*(r-q*m),q))
        if extra >= denominator:
            continue
        # With extra and denominator fixed, a larger trim only shrinks the room.
        trim = ceiling(h*extra,denominator)
        if (trim <= residue and trim+3 <= a and h+2 <= a-trim+b-2 and
                denominator*m+extra <= max(0,(a-trim-1)*(b-1)+1-h)):
            return True
    return False


def greedy(q, v, h, s):
    if v <= 0:
        return []
    for group in range(1,min(q,h)+1):
        count, tail = divmod(q,group)
        capacity = group*s//h
        if not capacity or v > count*capacity+tail*s//h:
            continue
        full = min(count,v//capacity)
        rest = v-full*capacity
        blocks = [(group,capacity,full)] if full else []
        rows_left = q-full*group
        if rest:
            partial = min(group,rows_left)
            blocks.append((partial,rest,1))
            rows_left -= partial
        if rows_left:
            blocks.append((1,0,rows_left))
        assert sum(g*t for g,e,t in blocks)==q
        assert sum(e*t for g,e,t in blocks)==v
        assert all(h*e<=g*s for g,e,_ in blocks)
        return blocks
    raise ValueError("The dimension budget cannot fund this packet schedule")


def analyze(b, use_top=False):
    if b < 193:
        raise ValueError("The critical two-fifths line starts at b=193")
    a = 10
    axes = a+b-2
    line = 43*axes//5
    r = ceiling(a*b*line,axes+line)
    normal_dimension = a*b-r
    top = min((a-1)*(b-1),r*axes//normal_dimension)
    c = top if use_top else line
    h = normal_dimension-axes
    slack = r*(axes+c)-a*b*c
    if h <= 2:
        return c,r,h,slack,"low height",[]
    q = r-c
    if a+2*h <= b+1:
        q = r-c
        short = q*max(0,axes%h-(a-3)) <= slack
    else:
        short = marked_fit(a,b,r,c,h)
    if short:
        return c,r,h,slack,"short axis",[]
    if marked_fit(b,a,r,c,h):
        return c,r,h,slack,"transposed",[]
    m,s = divmod(normal_dimension,h)
    v = r-q*m
    plan = greedy(q,v,h,s)
    assert sum((g*m+e)*t for g,e,t in plan)==r
    return c,r,h,slack,"cyclic candidate",plan


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("first",type=int)
    p.add_argument("last",type=int)
    p.add_argument("--top",action="store_true",help="Use the top of each ray rank plateau")
    p.add_argument("--gaps-only",action="store_true",help="Show only cases needing another construction")
    args=p.parse_args()
    if args.first<193 or args.first>args.last:
        p.error("Use 193 <= first <= last")
    print("b\tc\tcount\theight\tslack\tmethod\t(copies x groups/shared)")
    for b in range(args.first,args.last+1):
        c,r,h,slack,method,blocks=analyze(b,args.top)
        if args.gaps_only and method!="cyclic candidate":
            continue
        text=" + ".join(f"{copies} x {g}/{e}" for g,e,copies in blocks)
        print(b,c,r,h,slack,method,text,sep="\t")


if __name__=="__main__":
    main()
