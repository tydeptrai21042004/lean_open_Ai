#!/usr/bin/env python3
"""Exact finite analogues of the direct mixed-Haar reflection and positive cube region."""
from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction
import json
R=Random(23857); count=Counter(); W=list(product((0,1),repeat=3))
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
for N in range(2,6):
    for _ in range(12):
        F={w:[(R.randint(-2,2),R.randint(-2,2)) for x in range(N)] for w in W}
        def raw(F,x,a,b,c):
            return pr(conj(F[w][(x+w[0]*a+w[1]*b+w[2]*c)%N]) if sum(w)%2 else F[w][(x+w[0]*a+w[1]*b+w[2]*c)%N] for w in W)
        def half(F,j,a,b,x):
            return pr((F[0,0,j][x],conj(F[1,0,j][(x+a)%N]),conj(F[0,1,j][(x+b)%N]),F[1,1,j][(x+a+b)%N]))
        def cube(F):return sm(raw(F,*z) for z in product(range(N),repeat=4))
        for x,a,b,c in product(range(N),repeat=4):
            assert raw(F,x,a,b,c)==mul(half(F,0,a,b,x),conj(half(F,1,a,b,(x+c)%N)))
            count['mixed_face']+=1
        energies=[]
        for j in (0,1):
            refl={w:F[w[0],w[1],j] for w in W}
            e=sum(sq(sm(half(F,j,a,b,x) for x in range(N))) for a,b in product(range(N),repeat=2))
            assert cube(refl)==(e,0)
            energies.append(e);count['reflected_energy']+=1
        val=cube(F)
        assert val==sm(mul(sm(half(F,0,a,b,x) for x in range(N)),conj(sm(half(F,1,a,b,y) for y in range(N)))) for a,b in product(range(N),repeat=2))
        count['mixed_pair_identity']+=1
        assert sq(val)<=energies[0]*energies[1];count['last_axis_reflection']+=1
        for axis in (0,1):
            def swap(w):
                r=list(w);r[axis],r[2]=r[2],r[axis];return tuple(r)
            assert cube({w:F[swap(w)] for w in W})==val
            count['axis_permutation_model']+=1
# Every vertex of the explicit positive-region box belongs to [0,1).
# Rational grid endpoints and interior values, including boundary x=1/4.
for _ in range(500):
    x=Fraction(R.randint(0,32),128)
    a,b,c=(Fraction(R.randint(0,16),128) for _ in range(3))
    for w in W:assert 0<=x+w[0]*a+w[1]*b+w[2]*c<1
    count['positive_region']+=1
print(json.dumps({'total':sum(count.values()),'checks':dict(count),'kernel_verified':False},indent=2))
