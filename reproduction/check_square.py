"""Exact integer Bernstein certificate for the four-phase threshold.
No interval package, floating-point, numerical optimizer or network required.
Python 3.10+ with assertions enabled. Input is the frequency table only.
"""
from pathlib import Path
import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import comb, lcm

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
data = json.loads(Path(__file__).with_name('endpoint_sym_certificate.json').read_text())
bases = data['bases']
weights = [Q(w) for w in data['weights']]
assert len(bases)==len(weights)==len(data['terms'])==2
assert all(w>0 for w in weights) and sum(weights)==1
assert Q(data['lambda_'])==Q(1,7)

@lru_cache(None)
def T(n):
    if n<2:
        return [1] if n==0 else [0,1]
    r=[0]+[2*v for v in T(n-1)]
    for j,v in enumerate(T(n-2)):
        r[j]-=v
    return r

def integer(p):
    d=lcm(*(v.denominator for v in p.values()))
    return {k:int(v*d) for k,v in p.items() if v}

def polynomials():
    """Match the full Laurent coefficient table after symmetrizing all inputs."""
    z=Counter()
    for b,t,w in zip(bases,data['terms'],weights):
        assert len(b)==2 and all(len(row)==4 and sum(row)==0 for row in b)
        f=Counter()
        for m,n,value in t:
            assert all(type(x)==int for x in [m,n,*b[0],*b[1]])
            c=Q(value)
            k=[m*r+n*s for r,s in zip(*b)]
            for v in permutations(k):
                z[v]+=c/48
                z[tuple(-a for a in v)]+=c/48
            a=2*m+n
            # In angles u/2 and v-u/2 the mixed sine products cancel.
            if a*n:
                f[abs(a),abs(n),a*n>0]+=c
            else:
                f[abs(a),abs(n),None]+=c
        h=Counter()
        for (a,bn,sgn),c in f.items():
            if sgn is not None:
                assert f[a,bn,not sgn]==c
            for i,r in enumerate(T(a)):
                for j,s in enumerate(T(bn)):
                    h[i,j]+=c*r*s
        assert all((i+j)%2==0 for (i,j),c in h.items() if c)
        neg=Counter({k:-c for k,c in h.items()})
        neg[0,0]+=w
        yield integer(h)
        yield integer(neg)
    z[(0,)*4]-=Q(2,7)
    for i,j in permutations(range(4),2):
        z[tuple(int(m==i)-int(m==j) for m in range(4))]-=Q(3,56)
    assert all(c==0 for c in z.values())

@lru_cache(None)
def transform(a,b,d,n):
    """Positive rescaling of x^i to Bernstein coefficients on [a/d,b/d]."""
    return [[d**(n-i)*sum(comb(i,t)*comb(n-i,j-t)*a**(i-t)*b**t
            for t in range(max(0,j+i-n),min(i,j)+1))
            for j in range(n+1)] for i in range(n+1)]

def positive(p,a,b,c,e,d):
    m=max(i for i,j in p)
    n=max(j for i,j in p)
    A=transform(a,b,d,m)
    B=transform(c,e,d,n)
    for i in range(m+1):
        row=[0]*(n+1)
        for (u,v),z in p.items():
            row[v]+=z*A[u][i]
        for j in range(n+1):
            if sum(row[v]*B[v][j] for v in range(n+1))<0:
                return False
    return True

def diff(p,k):
    return {(i-(k==0),j-(k==1)):v*(i,j)[k] for (i,j),v in p.items() if (i,j)[k]}

def critical_patch(p):
    # At (1/2,1/2) use stationary contact and diagonal dominance of the Hessian.
    px,py=diff(p,0),diff(p,1)
    for g in [p,px,py]:
        assert sum(v*Q(1,2)**(i+j) for (i,j),v in g.items())==0
    for diag in [diff(px,0),diff(py,1)]:
        for sign in [-1,1]:
            g=Counter(diag)
            for k,v in diff(px,1).items():
                g[k]+=sign*v
            assert positive(g,31,33,31,33,64)
    return True

def certify(p,patch):
    # Central symmetry reduces the domain to [0,1] x [-1,1].
    stack=[(0,-1,1),(0,0,1)]
    counts=Counter()
    while stack:
        a,c,d=stack.pop()
        if positive(p,a,a+1,c,c+1,d):
            counts[d]+=1
        elif patch and all(31*d<=64*q and 64*(q+1)<=33*d for q in [a,c]):
            counts['Hessian']+=1
        else:
            assert d<4096,(a,c,d)
            for i,j in product(range(2),repeat=2):
                stack.append((2*a+i,2*c+j,2*d))
    return dict(counts)

def lower():
    # Sum over all affine lines directly; each quotient has nine fibres.
    W={}
    score=Q(0)
    for v in product(range(3),repeat=3):
        a=(0,)+v
        t=sum(a.count(k)**2 for k in range(3))
        W[v]={16:1,10:Q(1,4),8:Q(1,4),6:Q(-1,2)}[t]
        score+=W[v]*Q(3*t-16,32)
    assert score==Q(15,8) and sum(W.values())==Q(-3,2)
    dirs={min(j,tuple(-x%3 for x in j)) for j in W if any(j)}
    assert len(dirs)==13
    for u in dirs:
        total=sum(max(0,sum(W[tuple((a+r*b)%3 for a,b in zip(v,u))]
                                  for r in range(3))) for v in W)
        assert total==Q(9,2)
    print('Lower: 13 directions, mass -3/2, value 15/8, ceiling 3/2.')

if __name__=='__main__':
    lower()
    for i,p in enumerate(polynomials()):
        print('Bound',i,certify(p,i==2 and critical_patch(p)))
    print('PASS: exact Laurent equality and polynomial ranges, lambda=1/7')
