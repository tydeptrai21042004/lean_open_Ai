#!/usr/bin/env python3
"""Exact Gaussian-integer models of bounded seminorm and tetrahedral L2.
Finite regression only; no Lean kernel claim.
"""
from itertools import product
from random import Random
from collections import Counter
from math import prod
import json
rng=Random(2381011); W=list(product(range(2),repeat=3)); counts=Counter()
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def sq(a):return a[0]**2+a[1]**2
def sm(xs):
    r=(0,0)
    for x in xs:r=add(r,x)
    return r
def pr(xs):
    r=(1,0)
    for x in xs:r=mul(r,x)
    return r
def raw(F,z,N):
    x,*h=z
    return pr(conj(F[w][(x+sum(a*b for a,b in zip(w,h)))%N]) if sum(w)%2 else F[w][(x+sum(a*b for a,b in zip(w,h)))%N] for w in W)
def cube(F,N):return sm(raw(F,z,N) for z in product(range(N),repeat=4))
def diag(f):return {w:f for w in W}
def lower_root(n,scale=1<<20):
    target=n*scale**8; lo=0; hi=1
    while hi**8<=target:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**8<=target:lo=m
        else:hi=m
    return lo
for N in range(2,6):
    for _ in range(12):
        f=[(rng.randint(-3,3),rng.randint(-3,3)) for i in range(N)]
        g=[(rng.randint(-3,3),rng.randint(-3,3)) for i in range(N)]
        c=(rng.randint(-3,3),rng.randint(-3,3))
        F={w:[(rng.randint(-2,2),rng.randint(-2,2)) for _ in range(N)] for w in W}
        C=cube(F,N); SC=cube({w:[mul(c,x) for x in F[w]] for w in W},N)
        assert SC==mul((sq(c)**4,0),C);counts['mixed_complex_scaling']+=1
        A,B,D=(cube(diag(h),N) for h in (f,g,[add(x,y) for x,y in zip(f,g)]))
        assert A[1]==B[1]==D[1]==0 and min(A[0],B[0],D[0])>=0
        assert cube(diag([mul(c,x) for x in f]),N)==(sq(c)**4*A[0],0);counts['diagonal_homogeneity']+=1
        assert D[0]*(1<<20)**8 <= (lower_root(A[0])+lower_root(B[0]))**8;counts['triangle_certified_lower_roots']+=1
        assert sq(C)<=prod(sum(sq(x) for x in F[w]) for w in W);counts['mixed_L2']+=1
        z=tuple(rng.randrange(N) for _ in range(4))
        exp=sm(raw({w:(f if s[i]==0 else g) for i,w in enumerate(W)},z,N) for s in product(range(2),repeat=8))
        assert exp==raw(diag([add(x,y) for x,y in zip(f,g)]),z,N);counts['256_choice_expansion']+=1
        a,b=rng.randrange(10),rng.randrange(10)
        assert sum(prod(a if j==0 else b for j in s) for s in product(range(2),repeat=8))==(a+b)**8;counts['choice_mass']+=1
        for z in product(range(N),repeat=4):
            x,h1,h2,h3=z
            lo=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
            hi=[(1,1,1),(0,1,1),(1,0,1),(1,1,0)]
            coords=[x,x+h1,x+h2,x+h3,x+h1+h2+h3,x+h2+h3,x+h1+h3,x+h1+h2]
            assert sq(raw(F,z,N))==prod(sq(F[w][v%N]) for w,v in zip(lo+hi,coords));counts['tetrahedral_norm_squared']+=1
# exact zero and equality cases
for N in range(2,6):
    f=[(1,0)]*N; z=[(0,0)]*N
    assert cube(diag(z),N)==(0,0)
    assert cube(diag([add(x,y) for x,y in zip(f,z)]),N)==cube(diag(f),N)
    assert cube(diag([add(x,x) for x in f]),N)==(256*N**4,0)
    counts['degenerate_and_equal_cases']+=3
# Hard truncation: the integrand is exactly zero or unchanged, and the
# finite cube stabilizes after the common maximum squared norm threshold.
for N in range(2,6):
    for _ in range(8):
        F={w:[(rng.randint(-8,8),rng.randint(-8,8)) for x in range(N)] for w in W}
        threshold=rng.randrange(12)
        E={w:[v if sq(v)<=threshold**2 else (0,0) for v in F[w]] for w in W}
        for z in product(range(N),repeat=4):
            x,*h=z
            keep=all(sq(F[w][(x+sum(a*b for a,b in zip(w,h)))%N])<=threshold**2 for w in W)
            assert raw(E,z,N)==(raw(F,z,N) if keep else (0,0));counts['hard_truncation_mask']+=1
        maximum=max(sq(v) for vs in F.values() for v in vs)
        E={w:[v if sq(v)<=(maximum+1)**2 else (0,0) for v in F[w]] for w in W}
        assert cube(E,N)==cube(F,N);counts['finite_truncation_stabilization']+=1
print(json.dumps({'total':sum(counts.values()),'checks':dict(counts),'kernel_verified':False},indent=2))
