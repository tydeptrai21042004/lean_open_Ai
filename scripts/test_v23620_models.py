#!/usr/bin/env python3
"""Finite exact arithmetic regressions, not a proof of the continuous claims."""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random
from math import prod
import json
rng=Random(23620)
checks=Counter()
# Uniform finite Haar analogues, including each marginal and both tetrahedra.
for N in range(2,9):
    z=list(product(range(N),repeat=4))
    lo=lambda p: (p[0],*((p[0]+a)%N for a in p[1:]))
    hi=lambda p: (sum(p)%N,*((sum(p)-a)%N for a in p[1:]))
    for T in (lo,hi):
        assert len(set(map(T,z)))==N**4
        checks['tetrahedron_reindex']+=1
    for w in product((0,1),repeat=3):
        vertices=Counter((p[0]+sum(a*b for a,b in zip(p[1:],w)))%N for p in z)
        assert vertices==Counter({j:N**3 for j in range(N)})
        checks['uniform_vertex_marginal']+=1
    # Clear the normalization; squared Cauchy-Schwarz is exact rational arithmetic.
    for _ in range(8):
        f=[[rng.randint(0,6) for _ in range(N)] for _ in range(4)]
        g=[[rng.randint(0,6) for _ in range(N)] for _ in range(4)]
        A=[prod(f[i][a] for i,a in enumerate(lo(p))) for p in z]
        B=[prod(g[i][a] for i,a in enumerate(hi(p))) for p in z]
        SA=prod(sum(a*a for a in h) for h in f)
        SB=prod(sum(a*a for a in h) for h in g)
        assert sum(a*a for a in A)==SA and sum(b*b for b in B)==SB
        assert sum(a*b for a,b in zip(A,B))**2<=SA*SB
        checks['positive_cube_L2']+=1
    for _ in range(8):
        # Mixed real bounded cube integrands; real inputs are a special case.
        f=[Q(rng.randint(-4,4),4) for _ in range(N)]
        g=[Q(rng.randint(-4,4),4) for _ in range(N)]
        W=list(product((0,1),repeat=3))
        # work with scaled integers; multiply L1 bound by common denominators
        f4=[int(4*a) for a in f]; g4=[int(4*a) for a in g]
        lhs=0
        for p in z:
            v=[(p[0]+sum(a*b for a,b in zip(p[1:],w)))%N for w in W]
            lhs+=abs(prod(f4[j] for j in v)-prod(g4[j] for j in v))
        rhs=8*N**3*4**7*sum(abs(a-b) for a,b in zip(f4,g4))
        assert lhs<=rhs
        checks['bounded_raw_cube_L1']+=1
# Fixed families, common Fourier support, exactly unimodular fourth roots of unity.
for _ in range(250):
    count=rng.randrange(1,10); modes=list(range(-7,8)); cutoff=rng.randrange(0,7)
    c=[[rng.randint(-20,20) for _ in modes] for _ in range(count)]
    weights=[rng.choice((1,1j,-1,-1j)) for _ in range(count)]
    roots=(1,1j,-1,-1j)
    # Gaussian integer sums: small exact integer coordinates, no rounding in arithmetic.
    shell=[sum(abs(a) for a,m in zip(row,modes) if abs(m)>cutoff) for row in c]
    eps=max(shell)
    for x in range(4):
        full=sum(weights[i]*sum(a*roots[(m*x)%4] for a,m in zip(row,modes)) for i,row in enumerate(c))
        trunc=sum(weights[i]*sum(a*roots[(m*x)%4] for a,m in zip(row,modes) if abs(m)<=cutoff) for i,row in enumerate(c))
        diff=full-trunc
        assert int(diff.real)**2+int(diff.imag)**2<=(count*eps)**2
        checks['uniform_family_truncation']+=1
    assert sum(shell)<=count*eps
    checks['finite_family_mass']+=1
for _ in range(300):
    a,b=Q(rng.randint(-20,20),20),Q(rng.randint(-20,20),20)
    A,B=Q(rng.randint(-40,40),20),Q(rng.randint(-40,40),20)
    e,d=abs(a-A),abs(b-B)
    assert abs(a*b-A*B)<=e+d+e*d
    checks['product_approximation']+=1
print(json.dumps({'total':sum(checks.values()),'checks':dict(checks),'kernel_verified':False},indent=2))
