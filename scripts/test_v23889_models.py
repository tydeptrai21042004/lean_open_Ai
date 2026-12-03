#!/usr/bin/env python3
"""Finite exact checks for V238.8–9: cyclic relabeling and GCS power."""
from itertools import product
from collections import Counter
from random import Random
import json
rng=Random(23889); counts=Counter(); W=list(product(range(2),repeat=3))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def sq(a):return a[0]**2+a[1]**2
def sm(xs):
    r=(0,0)
    for v in xs:r=add(r,v)
    return r
def pr(xs):
    r=(1,0)
    for v in xs:r=mul(r,v)
    return r
def rotate(F):return {w:F[w[1],w[2],w[0]] for w in W}
def reflect(F,j,b):return {w:F[w[:j]+(b,)+w[j+1:]] for w in W}
for N in range(2,6):
    for _ in range(8):
        F={w:[(rng.randint(-2,2),rng.randint(-2,2)) for x in range(N)] for w in W}
        def raw(F,x,a,b,c):
            return pr(conj(F[w][(x+w[0]*a+w[1]*b+w[2]*c)%N]) if sum(w)%2 else F[w][(x+w[0]*a+w[1]*b+w[2]*c)%N] for w in W)
        def cube(F):return sm(raw(F,*z) for z in product(range(N),repeat=4))
        for x,a,b,c in product(range(N),repeat=4):
            assert raw(rotate(F),x,a,b,c)==raw(F,x,b,c,a); counts['cyclic_raw_identity']+=1
        for j in range(2):
            for b in range(2):
                assert rotate(reflect(F,j,b))==reflect(rotate(F),j+1,b); counts['reflection_transport']+=1
        L=cube(F)
        assert cube(rotate(F))==L; counts['cyclic_integral']+=1
        for j in range(3):
            A,B=(cube(reflect(F,j,b)) for b in range(2))
            assert A[1]==B[1]==0 and A[0]>=0 and B[0]>=0
            assert sq(L)<=A[0]*B[0]; counts['all_axis_reflection']+=1
        d=[cube({w:F[v] for w in W}) for v in W]
        assert all(v[0]>=0 and v[1]==0 for v in d); counts['diagonal_energy']+=8
        rhs=1
        for v in d:rhs*=v[0]
        assert sq(L)**4<=rhs; counts['gcs_eighth_power']+=1
# Degenerate zero inputs and zero cube energies: no positive-root assumption.
N=2
F={w:[(0,0) if w==(0,0,0) else (1,0) for x in range(N)] for w in W}
assert cube(F)==(0,0);counts['zero_input']+=1
print(json.dumps({'total':sum(counts.values()),'checks':dict(counts),'kernel_verified':False},indent=2))
