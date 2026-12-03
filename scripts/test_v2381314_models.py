#!/usr/bin/env python3
"""Finite exact arithmetic checks of V238.13–14; not Lean verification."""
from itertools import product
from random import Random
from fractions import Fraction as Q
from collections import Counter
import json
rng=Random(2381314); W=list(product(range(2),repeat=3)); counts=Counter()
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def sq(a):return a[0]**2+a[1]**2
def sm(xs):
    r=(0,0)
    for x in xs:r=add(r,x)
    return r
def raw(F,z,N):
    x,*h=z; r=(1,0)
    for w in W:
        a=F[w][(x+sum(a*b for a,b in zip(w,h)))%N]
        r=mul(r,conj(a) if sum(w)%2 else a)
    return r
def cube(F,N):return sm(raw(F,z,N) for z in product(range(N),repeat=4))
def mass(f):return Q(sum(sq(x) for x in f),len(f))
def roots_interval(x, degree=8, scale=1<<32):
    n=x.numerator*scale**degree; d=x.denominator; lo=0; hi=1
    while hi**degree*d<=n:hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if m**degree*d<=n:lo=m
        else:hi=m
    if lo**degree*d==n:return Q(lo,scale),Q(lo,scale)
    return Q(lo,scale),Q(hi,scale)
for N in range(2,6):
    for _ in range(12):
        F={w:[(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(N)] for w in W}
        H={w:[(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(N)] for w in W}
        H0={w:list(H[w]) for w in W}
        CF,CH=cube(F,N),cube(H,N)
        e2=max(mass([sub(a,b) for a,b in zip(F[w],H[w])]) for w in W)
        M2=max(mass(A[w]) for A in (F,H) for w in W)
        assert Q(sq(sub(CF,CH)),N**8)<=64*e2*M2**7;counts['mixed_L2_continuity']+=1
        for j in W:
            A={**H0,j:F[j]}; D={**H0,j:[sub(a,b) for a,b in zip(F[j],H[j])]}
            for z in product(range(N),repeat=4):
                assert sub(raw(A,z,N),raw(H0,z,N))==raw(D,z,N);counts['pointwise_slot_replacement']+=1
            assert sub(cube(A,N),cube(H0,N))==cube(D,N);counts['integrated_slot_replacement']+=1
            H0=A
        assert H0==F
        f,g=F[W[0]],H[W[0]]
        a,b=(Q(cube({w:k for w in W},N)[0],N**4) for k in (f,g))
        assert a>=0 and b>=0
        l1,u1=roots_interval(a);l2,u2=roots_interval(b)
        ub=max(u1-l2,u2-l1)
        assert ub**2<=mass([sub(x,y) for x,y in zip(f,g)]);counts['certified_U_Lipschitz']+=1
# Exact model of the quotient section and supported interval: rational points,
# including endpoints and points outside the fundamental window.
for den in (4,8,16,32):
    for k in range(-20*den,35*den):
        x=Q(k,den); r=(x+1)%16-1
        if r==-1:r=Q(15)
        assert -1<r<=15 and (x-r)%16==0
        assert (0<=r<1)==(0<=x%16<1);counts['circle_representative']+=1
for _ in range(1200):
    x=Q(rng.randrange(257),1024); h=[Q(rng.randrange(129),1024) for _ in range(3)]
    for w in W:
        v=x+sum(a*b for a,b in zip(w,h)); assert 0<=v<=Q(5,8)<1;counts['positive_box_vertex']+=1
assert Q(1,64)*Q(1,128)**3==Q(1,134217728);counts['probability_box_mass']+=1
for L in range(1,65):
    N=16*L
    # Discrete sample counts within the same real support box, including endpoints.
    n0=L//4+1; n1=L//8+1
    assert Q(n0*n1**3,N**4)>=Q(1,134217728);counts['grid_positive_denominator_bound']+=1
print(json.dumps({'total':sum(counts.values()),'checks':dict(counts),'kernel_verified':False},indent=2))
