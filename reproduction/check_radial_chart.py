"""Alternative exact positivity proof for the h1 endpoint range.
Run from this directory: python3 check_radial_chart.py (without -O).
The opposite-sign quadrant still uses ordinary dyadic Bernstein tiles.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from check_square import polynomials


def bernstein_tests(p):
    """Ordinary monomial-to-normalized-Bernstein change of basis on [0,1]^2."""
    m = max(i for i,j in p)
    n = max(j for i,j in p)
    return [
        sum(v * Q(comb(k,i),comb(m,i)) * Q(comb(l,j),comb(n,j))
            for (i,j),v in p.items() if i<=k and j<=l)
        for k,l in product(range(m+1),range(n+1))
    ]


def radial(p):
    tests = []
    for sx,sy,swap in product((-1,1),(-1,1),(False,True)):
        q = defaultdict(Q)
        for (i,j),c in p.items():
            for I,J in product(range(i+1),range(j+1)):
                q[I+J, I if swap else J] += Q(c*comb(i,I)*comb(j,J)*sx**I*sy**J, 2**(i+j))
        assert all(c == 0 for (i,j),c in q.items() if i < 2)
        coefficients = bernstein_tests({(i-2,j):c for (i,j),c in q.items() if c})
        assert all(c > 0 for c in coefficients)
        tests.extend(coefficients)
    assert len(tests)==336
    return len(tests)


def opposite(p):
    """Certify [0,1] x [-1,0], independently of the original adaptive stack."""
    def affine(ax,ay,h):
        q = defaultdict(Q)
        for (i,j),k in p.items():
            for I,J in product(range(i+1),range(j+1)):
                q[I,J] += k*comb(i,I)*comb(j,J)*ax**(i-I)*ay**(j-J)*h**(I+J)
        return {ij:c for ij,c in q.items() if c}
    stack=[(Q(0),Q(-1),Q(1))]
    done=[]
    while stack:
        ax,ay,h=stack.pop()
        cs=bernstein_tests(affine(ax,ay,h))
        if min(cs)>=0:
            done.append((ax,ay,h))
        else:
            assert h>Q(1,128)
            h/=2
            stack.extend((ax+i*h,ay+j*h,h) for i,j in product(range(2),repeat=2))
    assert sum(h*h for _,_,h in done)==1
    return done


if __name__ == '__main__':
    p=list(polynomials())[2]
    assert all((i+j)%2==0 for i,j in p)
    print(f"radial charts: {radial(p)} strictly positive rational coefficients")
    tiles=opposite(p)
    print(f"opposite quadrant: {len(tiles)} tiles, minimum side {min(h for _,_,h in tiles)}")
