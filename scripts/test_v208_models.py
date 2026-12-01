#!/usr/bin/env python3
"""Independent finite arithmetic regressions for V204–V208.
These are not Lean elaboration, proofs of the cover theorem, or certificates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
rng = Random(208)
checks = Counter()
for _ in range(500):
    scales = range(rng.randrange(1, 21))
    universe = list(product(range(5), repeat=2))
    tuples = {s:set(rng.sample(universe,rng.randrange(26))) for s in scales}
    distinct = set().union(*tuples.values())
    occurrences = Counter(t for v in tuples.values() for t in v)
    L = max([1,*occurrences.values()])
    assert sum(map(len,tuples.values())) <= L*len(distinct)
    checks['distinct_tuple_mass'] += 1
for _ in range(500):
    # Actual ranges separated by an integer margin, including later-block witnesses.
    d=rng.randrange(12); mu=Q(1,rng.randrange(1,100)); nu=Q(rng.randrange(1,50))
    gamma=10**6*(d+1)**2*nu/mu
    k=0
    while Q(2)**k < gamma: k+=1
    f=rng.randrange(-100,100)
    F=[f,f+1]; G=list(range(f+2,f+k+2)); B=[f+k+2,f+k+5]; A=[f+k+6,f+k+7]
    future=[f-1,f-2,f-9]
    R=max(Q(2)**s for s in B); Rf=min(Q(2)**s for s in F)
    assert all(Q(2)**s>=R for s in A)
    assert all(Rf<=Q(2)**s<=R for s in F)
    assert all(gamma*Q(2)**t<=Q(2)**s for s in B for t in F+future)
    assert all(Q(2)**s<=Rf for s in future)
    checks['actual_scale_margins']+=1
for _ in range(500):
    J=rng.randrange(0,5); K=rng.randrange(0,5)
    p=list(product(range(J),range(K)))
    count=sum(1 for _ in product(range(J),range(4),p,p,p))
    assert count==4*J**4*K**3
    checks['future_key_cardinality']+=1
for _ in range(500):
    L=Q(rng.randrange(1,20)); alpha=Q(1,rng.randrange(1,30)); kappa=alpha**2
    J=3*L/alpha; K=20480001*(L/kappa)**6
    C2=Q(8*16**7*344**2)
    assert 4*C2*L*J**4*K**4==4*C2*3**4*20480001**4*L**29/(alpha**4*kappa**24)
    x=Q(rng.randrange(1,100000),rng.randrange(1,1000))
    assert 2+4*x <= 4*(2+x)
    checks['global_exponents_and_log_argument']+=1
print(json.dumps({'checks':dict(checks),'passed':sum(checks.values()),'kernel_verified':False},indent=2))
