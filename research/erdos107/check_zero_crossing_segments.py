"""Check the chord sign test and the nested crossing regions of the swapped pair."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_angular_exceptions import sixteen_points, split_point
from check_controls import determinant
from check_mandatory_cap_edges import line, negate
from check_shared_cap_wedges import side_avoids


def between(low, high):
    if low and high:
        return (max(low)+min(high))/2
    if low:
        return max(low)+1
    if high:
        return min(high)-1
    return Fraction(0)


def interior(guards):
    """Find a rational point in a strict intersection by eliminating y."""
    bounds = [(-Fraction(a,b),-Fraction(c,b),b>0) for a,b,c in guards if b]
    lower = [(m,d) for m,d,is_low in bounds if is_low]
    upper = [(m,d) for m,d,is_low in bounds if not is_low]
    horizontal = [(a,c) for a,b,c in guards if b==0]
    horizontal.extend((j-k,b-a) for k,a in lower for j,b in upper)
    if any(a==0 and c<=0 for a,c in horizontal):
        return None
    xl = [-Fraction(c,a) for a,c in horizontal if a>0]
    xh = [-Fraction(c,a) for a,c in horizontal if a<0]
    if xl and xh and max(xl)>=min(xh):
        return None
    x = between(xl,xh)
    y = between([m*x+d for m,d in lower],[m*x+d for m,d in upper])
    assert all(a*x+b*y+c>0 for a,b,c in guards)
    return x,y


def meets(c, a, r, z):
    h, low = determinant(c,a,r), determinant(c,a,z)
    assert h>0>low
    t = Fraction(h,h-low)
    hit = [x+t*(y-x) for x,y in zip(r,z)]
    axis = next(i for i in range(2) if a[i]!=c[i])
    u = (hit[axis]-c[axis])/(a[axis]-c[axis])
    assert 0<t<1 and determinant(c,a,hit)==0
    return 0<u<1


def main():
    sources, cells = 0, 0
    for flag in (False,True):
        for slot in range(2,14):
            p = split_point(sixteen_points(flag,False),slot)
            if not side_avoids(p):
                continue
            c,a = p[:2]
            first,second = p[slot+2:slot+4]
            assert determinant(c,first,second)>0>determinant(a,first,second)
            forms = [line(anchor,q) for q in (first,second) for anchor in (c,a)]
            population = Counter()
            for signs in product((False,True),repeat=4):
                guards = [negate(line(c,a)),*(form if pos else negate(form) for form,pos in zip(forms,signs))]
                z = interior(guards)
                if z is None:
                    continue
                crossing = tuple(meets(c,a,q,z) for q in (first,second))
                for i,q in enumerate((first,second)):
                    left,right = determinant(c,q,z),determinant(a,q,z)
                    assert crossing[i] == (left<0<right)
                    assert (not crossing[i]) == (left*right>0)
                assert not crossing[1] or crossing[0]
                if not any(crossing):
                    assert len(set(signs))==1
                population[crossing] += 1
                cells += 1
            assert set(population)=={(False,False),(True,False),(True,True)}
            sources += 1
    assert sources==12
    print(f'{sources} seeds and {cells} nonempty sign regions verified by exact chord intersections.')
    print('Both twins can cross, the first alone can cross, or neither can cross.')


if __name__=='__main__':
    main()
