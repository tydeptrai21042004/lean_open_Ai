#!/usr/bin/env python3
"""Exact finite support and incidence checks; NOT Lean kernel checks."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from random import Random
r=Random(116)
checks={"local_lattice_boxes":0,"translated_support":0,"pair_mass":0}
for _ in range(400):
    d=r.randrange(5)
    x=[F(r.randrange(-10**8,10**8),r.randrange(1,20)) for i in range(d)]
    R=F(r.randrange(0,7),2)
    ranges=[range(ceil(a-R),floor(a+R)+1) for a in x]
    box=set(product(*ranges))
    assert len(box)<=(2*R+1)**d
    assert all(all(abs(a-b)<=R for a,b in zip(x,n)) for n in box)
    checks['local_lattice_boxes']+=1
    e=[F(r.randrange(-4,5),4) for _ in x]
    shifted=set(product(*(range(ceil(a+b-R),floor(a+b+R)+1) for a,b in zip(x,e))))
    common=set(product(*(range(ceil(a-R-1),floor(a+R+1)+1) for a in x)))
    assert box|shifted <= common
    checks['translated_support']+=1
# Latin-square tuples: any pair determines the tuple across all scales.
# Both 3-core and 4-core cases (4th role uses a second linear form mod prime).
for _ in range(500):
    M=r.choice([3,5,7,11]); L=r.randrange(1,6); S=r.randrange(1,15)
    roles=r.choice([3,4]); scales=[set() for _ in range(S)]
    tuples=[(a,b,(a+b)%M, (a+2*b)%M if roles==4 else 0) for a,b in product(range(M),repeat=2)]
    for t in tuples:
        for s in r.sample(range(S),r.randrange(min(L,S)+1)):
            scales[s].add(t)
    for i in range(roles):
        for j in range(i+1,roles):
            pairsets=[{(t[i],t[j]) for t in es} for es in scales]
            assert all(len(es)==len(ps)<=M*M for es,ps in zip(scales,pairsets))
            assert all(sum((a,b) in ps for ps in pairsets)<=L for a,b in product(range(M),repeat=2))
            assert sum(map(len,scales))<=L*M*M
            checks['pair_mass']+=1
print(checks, 'total',sum(checks.values()))
