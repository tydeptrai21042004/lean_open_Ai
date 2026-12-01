#!/usr/bin/env python3
"""Finite exact regressions for concrete lattice shells and derivative jets.
No numerical experiment is a proof of the Lean declarations."""
from itertools import product
from fractions import Fraction as F
from math import factorial
from random import Random
from collections import defaultdict

counts = defaultdict(int)
rng = Random(2367)
# Full finite shells (not just a clipped sample). Shell zero includes the zero
# vector and the d=0 case has a single empty vector.
for d in range(5):
    for n in range(4 if d <= 3 else 3):
        R = 2**(n+1)-2
        shell = [v for v in product(range(-R,R+1),repeat=d)
                 if (1+max(map(abs,v),default=0)).bit_length()-1 == n]
        size = (2*R+1)**d - ((2*(2**n-2)+1)**d if n else 0)
        if d == 0: size = int(n == 0)
        assert len(shell) == size
        assert len(shell) <= (2*2**(n+1)+1)**d <= (5*2**n)**d
        for v in shell:
            encoded = tuple(x+2**(n+1) for x in v)
            assert all(0 <= z < 2*2**(n+1)+1 for z in encoded)
            assert tuple(z-2**(n+1) for z in encoded) == v
        counts['complete_shell_cases'] += 1
        for q in (1,2,3,7):
            D = F(7,3)
            mass = len(shell)*D/F((2**n)**(d+q))
            assert mass <= 5**d*D/F((2**n)**q)
            counts['shell_mass_cases'] += 1
# Independent polynomial differentiation: P'_k + L*P_k gives the polynomial
# multiplying exp(integral L); the two-step recurrence uses only L and mu.
# Exact complex rational arithmetic represented as pairs of Fractions.
def cadd(a,b): return a[0]+b[0],a[1]+b[1]
def cmul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k): return a[0]*k,a[1]*k
zero=(F(0),F(0)); one=(F(1),F(0))
def padd(p,q):
    z=[cadd(p[i] if i<len(p) else zero,q[i] if i<len(q) else zero) for i in range(max(len(p),len(q)))]
    while z and z[-1]==zero: z.pop()
    return z
def pmul(p,q):
    z=[zero]*(len(p)+len(q)-1) if p and q else []
    for i,a in enumerate(p):
        for j,b in enumerate(q): z[i+j]=cadd(z[i+j],cmul(a,b))
    return padd(z,[])
def pder(p): return [scale(p[i],i) for i in range(1,len(p))]
def peval(p,x):
    z=zero
    for a in reversed(p): z=cadd(scale(z,x),a)
    return z
for _ in range(150):
    mu=(F(rng.randint(-4,4),rng.randint(1,4)), F(rng.randint(-4,4),rng.randint(1,4)))
    b=(F(rng.randint(-4,4),rng.randint(1,4)), F(rng.randint(-4,4),rng.randint(1,4)))
    x=F(rng.randint(-4,4),rng.randint(1,4)); L=[b,mu]
    p=[[one]]
    for k in range(1,13): p.append(padd(pder(p[-1]),pmul(L,p[-1])))
    jet=[one,peval(L,x)]
    B=max(F(1),sum(map(abs,jet[1])),sum(map(abs,mu)))
    for k in range(1,12):
        jet.append(cadd(cmul(jet[1],jet[-1]),scale(cmul(mu,jet[-2]),k)))
    for k in range(13):
        assert peval(p[k],x)==jet[k]
        # l1 of real/imag gives a stronger bound than Euclidean norm here.
        assert sum(map(abs,jet[k]))<=factorial(k)*B**k
        counts['all_order_jet_cases']+=1
for k,v in counts.items(): print(f'{k}: {v} passed')
print(f'V236.7–V236.8 finite model checks: {sum(counts.values())} passed')
