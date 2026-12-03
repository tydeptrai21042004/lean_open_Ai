#!/usr/bin/env python3
"""Exact rational finite models of local residue sums, derivative support and pooling.
Not a Lean compilation or test of the full smooth chart theorem.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product
from collections import Counter
from math import comb, factorial, ceil, floor
rng=Random(23610); checks=Counter()

def box(P,a,u,R):
    return list(product(*(range(ceil((x-b-R)/P),floor((x-b+R)/P)+1) for x,b in zip(u,a))))

# Compact C^7 polynomial bump. The derivatives here are exact, but this
# finite-order model does not claim to prove the smooth/Gevrey construction.
k=8
def bump_der(p,t):
    if abs(t)>=1: return Q(0)
    return sum(((-1)**j*comb(k,j)*Q(factorial(2*j),factorial(2*j-p))*t**(2*j-p)
        for j in range(k+1) if 2*j>=p),Q(0))
for d in range(4):
    for _ in range(100):
        P=rng.randrange(1,6); a=[rng.randint(-6,6) for _ in range(d)]
        u=[Q(rng.randint(-30,30),4) for _ in range(d)]
        R=Q(rng.randint(0,12),4); L=Q(rng.randint(0,8),4)
        y=[x+L*Q(rng.randint(-4,4),4) for x in u]
        local=set(box(P,a,u,R+L)); actual=set(box(P,a,y,R))
        assert actual<=local
        assert len(actual)<= (2*R/P+1)**d
        for n in actual: assert all(abs(x-b-P*v)<=R for x,b,v in zip(y,a,n))
        checks['residue_box_local_support']+=1
for _ in range(220):
    P=rng.randint(1,5); a=rng.randint(-5,5); x=Q(rng.randint(-60,60),8)
    y=x+Q(rng.randint(-8,8),8); J=box(P,[a],[x],Q(2))
    for p in range(8):
        direct=sum((bump_der(p,y-a-P*n[0]) for n in box(P,[a],[y],Q(1))),Q(0))
        local=sum((bump_der(p,y-a-P*n[0]) for n in J),Q(0))
        shifted=sum((bump_der(p,y+P-a-P*n[0]) for n in box(P,[a],[y+P],Q(1))),Q(0))
        assert direct==local==shifted
        checks['local_derivative_chain_and_period']+=1
for _ in range(300):
    n=rng.randint(1,60); keys=[rng.randrange(9) for _ in range(n)]
    env=[Q(rng.randint(0,30),rng.randint(1,10)) for _ in range(n)]
    mass=[sum((e for e,key in zip(env,keys) if key==j),Q(0)) for j in range(9)]
    assert sum(mass)==sum(env)
    checks['pooled_collision_envelopes']+=1
for name,n in checks.items(): print(f'{name}: {n} passed')
print(f'V236.10–11 finite checks: {sum(checks.values())} passed')
