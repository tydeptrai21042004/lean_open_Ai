#!/usr/bin/env python3
"""Exact finite models for V236.12-13, not a test of the general analytic proof."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import comb, factorial, floor, ceil
from random import Random
rng=Random(23612); checks=Counter()

def box(P,a,u,R):
    return product(*(range(ceil((x-b-R)/P),floor((x-b+R)/P)+1) for x,b in zip(u,a)))

def bump(x):
    return max(Q(0),1-x*x)**4

def amp(s,w):
    a=Q(1)
    for x in (*s,*w): a*=bump(x)
    # An extra coupled polynomial factor: the two variables need not separate.
    return a*(1+sum((x*y for x,y in zip(s,w)),Q(0)))

def inner(P,a,s,u):
    return sum((amp(s,tuple(x-b-P*n for x,b,n in zip(u,a,v))) for v in box(P,a,u,Q(1))),Q(0))

def double(P0,P1,a,s,u):
    return sum((inner(P0,a,tuple(x-P1*n for x,n in zip(s,m)),u) for m in box(P1,[0]*len(s),s,Q(1))),Q(0))

for d in range(4):
    for _ in range(90):
        P0=rng.randint(1,5); P1=rng.randint(3,8); a=[rng.randint(-4,4) for _ in range(d)]
        s=[Q(rng.randint(-8,8),8) for _ in range(d)]
        u=[Q(rng.randint(-80,80),8) for _ in range(d)]
        m=[rng.randint(-12,12) for _ in range(d)]; n=[rng.randint(-12,12) for _ in range(d)]
        orig=double(P0,P1,a,s,u)
        assert orig==inner(P0,a,s,u)
        checks['central_box_agreement']+=1
        assert orig==double(P0,P1,a,[x+P1*k for x,k in zip(s,m)],u)
        checks['slow_lattice_period']+=1
        assert orig==double(P0,P1,a,s,[x+P0*k for x,k in zip(u,n)])
        checks['horizontal_lattice_period']+=1
        assert orig==double(P0,P1,a,[P1*(x/P1+k) for x,k in zip(s,m)],[P0*(x/P0+k) for x,k in zip(u,n)])
        checks['normalized_torus_fiber']+=1

# Arbitrary derivative data with exact Leibniz convolution at a point.
# Such finite jets are realized by polynomials with Taylor coefficients f_i/i!.
def leibniz(f,g,N):
    return [sum((comb(k,i)*f[i]*g[k-i] for i in range(k+1)),Q(0)) for k in range(N+1)]
for _ in range(250):
    N=rng.randint(0,10); A=Q(rng.randint(0,9),4)
    M=[Q(rng.randint(0,8),3) for _ in range(4)]
    jets=[[m*A**i*Q(rng.randint(-8,8),8) for i in range(N+1)] for m in M]
    fg=leibniz(jets[0],jets[1],N); hl=leibniz(jets[2],jets[3],N)
    out=leibniz(fg,hl,N)
    for k in range(N+1):
        assert abs(out[k])<=M[0]*M[1]*M[2]*M[3]*(4*A)**k
        checks['four_factor_horizon']+=1
        assert factorial(k)<= (N+1)**k
        checks['quadratic_factorial_horizon']+=1

for name,n in checks.items(): print(f'{name}: {n} passed')
print(f'V236.12–13 finite checks: {sum(checks.values())} passed')
