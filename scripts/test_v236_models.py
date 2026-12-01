#!/usr/bin/env python3
"""Exact-rational regression checks for V235.1/V236; not Lean certification."""
from fractions import Fraction as F
from itertools import product
from math import prod, factorial
from random import Random
rng = Random(236)
checks = 0
# The scalar implication of the two Minkowski estimates, using opposite indexing.
# These are test instances of the premises, not an independent test of Minkowski's theorem.
for _ in range(600):
    d = rng.randint(1, 6)
    lam = [F(rng.randint(1, 12), rng.randint(1, 12)) for _ in range(d)]
    opp = [F(rng.randint(1, 12)) for _ in range(d)]
    mu = [p/l for p,l in zip(opp,lam)]
    A = F(2**d)
    v,w = A/prod(lam), A/prod(mu)
    B = v*w
    assert all(l*m <= A*A/B for l,m in zip(lam,mu)); checks += 1
    det = F(rng.randint(1, 50), rng.randint(1, 50))
    a = F(2**d, factorial(d))
    v,w = a*det+rng.randint(0,4), a/det+rng.randint(0,4)
    assert v*w >= a*a; checks += 1
    b=F(rng.randint(1,9),rng.randint(1,9)); K=F(factorial(d)**2); L=16*K
    l = L*b+1; m=K/l
    assert m <= K/(L*b); checks += 1
    # Genuine integer row pairings, orthogonal primal and dual coordinates.
    N=[rng.randint(-9,9) if j<d//2 else 0 for j in range(d)]
    S=[0 if j<d//2 else rng.randint(-9,9) for j in range(d)]
    dot=sum(n*s for n,s in zip(N,S))
    assert abs(dot)<=b*K/(L*b)<1 and dot==0; checks+=1
# Actual integer shell lattice and rational coefficients in low dimensions.
for dim in range(1,5):
    for T in (1,2,3,4):
        shell=[v for v in product(range(-2*T+1,2*T),repeat=dim) if T<=1+max(map(abs,v))<2*T]
        C=F(4**dim); D=F(7,3); p=dim; q=3
        assert len(shell)<=C*T**p; checks+=1
        a=[D/F(T**(p+q))*F(rng.randint(-5,5),5) for _ in shell]
        assert sum(map(abs,a))<=C*D/F(T**q); checks+=1
# Exact pooled signed real coefficients (a subset of complex coefficients).
for _ in range(600):
    a=[[F(rng.randint(-10,10),rng.randint(1,9)) for _ in range(8)] for _ in range(5)]
    M=max(sum(map(abs,row)) for row in a)
    assert sum(abs(sum(col)) for col in zip(*a))<=5*M; checks+=1
    M=F(rng.randint(0,30),7); r=F(rng.randint(0,5),10); N=rng.randint(0,20)
    f=[M*r**n*F(rng.randint(0,10),10) for n in range(N)]
    assert sum(f)<=2*M*(1-r**N)<=2*M; checks+=1
    assert M/(1-r)<=2*M; checks+=1
# Actual rational frequency-coordinate denominator formula.
for _ in range(1000):
    d=rng.randint(0,8); A,B,P1,P0=[rng.randint(1,15) for _ in range(4)]
    n,ell=[rng.randint(-30,30) for _ in range(2)]
    b=[rng.randint(-10,10) for _ in range(d)]; p=[rng.randint(-50,50) for _ in range(d)]
    dot=sum(x*y for x,y in zip(b,p))
    num=n*B*P1*P0+dot*A*P0+ell*A*B*P1
    assert F(n,A)+F(dot,B*P1)+F(ell,P0)==F(num,A*B*P1*P0); checks+=1
print(f'V236 models: {checks} exact rational checks passed')
