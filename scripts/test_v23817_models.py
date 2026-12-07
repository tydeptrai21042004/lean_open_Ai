#!/usr/bin/env python3
"""Exact rational tests of the V238.17 tensor quadrature, not Lean proofs."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random
import json
rng=Random(23817)
counts=Counter()
# A continuous, period-16, bounded triangular coordinate with kink at 8.
def t(x):
    x %= 16
    return 1-min(x,16-x)/8
# For k>=0, the exact Haar moment of t(x)^k is 1/(k+1).
# A mixed nonseparable polynomial is a convex combination of monomials.
def integral(poly,mom):
    return sum(w*prod(mom[i][p] for i,p in enumerate(powers)) for w,powers in poly)
def prod(xs):
    out=Q(1)
    for x in xs: out*=x
    return out
haar=[Q(1,k+1) for k in range(5)]
for L in range(1,33):
    N=16*L
    grid=[t(Q(j,L)) for j in range(N)]
    weights=[Q(1,N)]*N
    assert sum(weights)==1
    counts['atomic_mass']+=1
    mesh=[sum(w*g**k for w,g in zip(weights,grid)) for k in range(5)]
    # t^k is k/8-Lipschitz (k<=4), hence uniform section error <= 1/(2L).
    eps=Q(1,2*L)
    for k in range(5):
        assert abs(mesh[k]-haar[k])<=eps
        counts['one_coordinate_moment']+=1
    for _ in range(100):
        coeff=[rng.randint(1,15) for _ in range(6)]
        poly=[(Q(w,sum(coeff)),tuple(rng.randrange(5) for _ in range(4))) for w in coeff]
        vals=[integral(poly,[mesh if i<j else haar for i in range(4)]) for j in range(5)]
        assert all(0<=v<=1 for v in vals)
        for i in range(4):
            assert abs(vals[i+1]-vals[i])<=eps
            counts['hybrid_coordinate_error']+=1
        assert abs(vals[-1]-vals[0])<=4*eps
        counts['four_coordinate_error']+=1
        assert abs(vals[-1]-vals[0])<=sum(abs(vals[i+1]-vals[i]) for i in range(4))
        counts['telescoping_error']+=1
# Independent explicit 4-D sums on small finite probability spaces, including
# complex values encoded exactly as pairs of rational real/imaginary parts.
for N in range(2,5):
    mu=[Q(1,N)]*N
    nu=[Q(2*(j+1),N*(N+1)) for j in range(N)]
    tuples=list(product(range(N),repeat=4))
    for _ in range(25):
        f={z:(Q(rng.randrange(-3,4),6),Q(rng.randrange(-3,4),6)) for z in tuples}
        # Use L1 norm on C as a conservative majorant of Euclidean norm.
        def norm(z): return abs(z[0])+abs(z[1])
        def avg(items):
            items=list(items)
            return tuple(sum(w*f[z][d] for w,z in items) for d in range(2))
        def sub(x,y): return tuple(a-b for a,b in zip(x,y))
        eps=[]
        for i in range(4):
            es=[]
            for fixed in product(range(N),repeat=3):
                zs=[fixed[:i]+(a,)+fixed[i:] for a in range(N)]
                es.append(norm(sub(avg(zip(mu,zs)),avg(zip(nu,zs)))))
            eps.append(max(es))
        vals=[avg((prod((nu if i<j else mu)[z[i]] for i in range(4)),z) for z in tuples) for j in range(5)]
        for i in range(4):
            assert norm(sub(vals[i+1],vals[i]))<=eps[i]
            counts['complex_hybrid_coordinate']+=1
        assert norm(sub(vals[-1],vals[0]))<=sum(eps)
        counts['complex_tensor_bound']+=1
print(json.dumps({'status':'PASS','checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
