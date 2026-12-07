#!/usr/bin/env python3
"""Exact arithmetic checks for mesh identification and perturbation, not Lean proofs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
import json
rng = Random(23818)
counts = Counter()
vertices = tuple(product(range(2), repeat=3))

def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def conj(a): return a[0], -a[1]

def cprod(xs):
    r=(1,0)
    for x in xs: r=mul(r,x)
    return r

def raw_complex(f):
    N=len(f); a=b=0
    for x,h1,h2,h3 in product(range(N), repeat=4):
        r=cprod((conj if sum(w)%2 else lambda t:t)(f[(x+w[0]*h1+w[1]*h2+w[2]*h3)%N]) for w in vertices)
        a+=r[0]; b+=r[1]
    return a,b

def face_complex(f):
    N=len(f); total=0
    for a,b in product(range(N),repeat=2):
        p=[cprod((f[x],conj(f[(x+a)%N]),conj(f[(x+b)%N]),f[(x+a+b)%N])) for x in range(N)]
        re=sum(v[0] for v in p); im=sum(v[1] for v in p)
        total+=re*re+im*im
    return total,0

for L in range(1,5):
    N=16*L
    for _ in range(200):
        x,*h=[rng.randrange(N) for _ in range(4)]
        for w in vertices:
            a=Q((x+sum(w[i]*h[i] for i in range(3)))%N,L)
            b=(Q(x,L)+sum(Q(w[i]*h[i],L) for i in range(3)))%16
            assert a==b
            counts['grid_vertex']+=1
    # Exact probability normalization and exact integration of arbitrary integer samples.
    f=[rng.randrange(-9,10) for _ in range(N)]
    assert sum(Q(1,N) for _ in f)==1
    assert sum(Q(t,N) for t in f)==Q(sum(f),N)
    counts['atomic_normalization']+=2

# Explicit independent four-fold sum vs the three-loop face-energy expression,
# including conjugation. Gaussian integers are exact, then divide by N^4*4^8.
for N in (2,3,4,5,6,8,16):
    for _ in range(3 if N==16 else 12):
        f=[rng.choice(((4,0),(0,4),(-4,0),(0,-4),(1,2),(0,0))) for _ in range(N)]
        d=raw_complex(f); e=face_complex(f)
        assert d==e and d[1]==0 and d[0]>=0
        assert Q(d[0],N**4*4**8)<=1
        counts['complex_cube_exact']+=1
    for _ in range(60):
        f=[rng.randrange(-4,5) for _ in range(N)]
        g=[rng.randrange(-4,5) for _ in range(N)]
        a=face_complex([(x,0) for x in f])[0]
        b=face_complex([(x,0) for x in g])[0]
        assert Q(abs(a-b),N**4*4**8)<=8*Q(sum(abs(x-y) for x,y in zip(f,g)),4*N)
        counts['normalized_perturbation']+=1

# Continuous triangular circle function, linear on each cell (all breakpoints
# are integer mesh locations); exact cell means equal endpoint midpoint values.
def f(x):
    x=x%16
    return 1-min(x,16-x)/8
for L in range(1,33):
    N=16*L; samples=[f(Q(j,L)) for j in range(N)]
    cells=[(f(Q(j,L))+f(Q(j+1,L)))/2 for j in range(N)]
    for a,b in zip(samples,cells):
        assert abs(a-b)<=Q(1,16*L)
        counts['continuous_cell_oscillation']+=1
    assert sum(cells)/N==Q(1,2)
    counts['cell_integral_exact']+=1
    # On this piecewise linear model, exact L1 difference from zero and
    # normalized grid L1 difference from zero both equal 1/2.
    assert sum(abs(a) for a in cells)/N==Q(1,2)
    counts['cell_L1_model']+=1
print(json.dumps({'status':'PASS','checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
