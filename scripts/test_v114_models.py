#!/usr/bin/env python3
"""Independent arithmetic checks, NOT execution or certification of Lean."""
from fractions import Fraction as F
from itertools import product
import random
import math


def log_floor(v):
    assert v>0
    n=v.numerator.bit_length()-v.denominator.bit_length()
    while F(2)**n>v:n-=1
    while F(2)**(n+1)<=v:n+=1
    return n


def log_ceil(v):
    n=log_floor(v)
    return n if F(2)**n==v else n+1


def qualifying(E, alpha, beta, ell=1, r=F(1)):
    out=set()
    for v in E:
        lo=log_ceil(r**ell*v/beta)
        hi=log_floor(r**ell*v/alpha)
        out.update(range(-(-lo//ell),hi//ell+1))
    return out

rng=random.Random(114)
cs=0
coeff={F(p,q) for p in range(-2,3) for q in (1,2)}
for L in [1,2,3,5,10,20,50,100,300,1000]:
    E={abs(a+b*2**(3*L)) for a,b in product(coeff,repeat=2)}-{F(0)}
    S=qualifying(E,F(1),F(2)**L)
    assert set(range(-L,1))|set(range(2*L,3*L+1)) <= S
    assert len(S)>=2*(L+1)
    cs+=1
# exact log-coordinate models for block packets, including negative offsets.
bs=0
for _ in range(2000):
    d=rng.randint(1,8); W=rng.randint(0,20); tau=rng.randint(0,15)
    K=max(1,2*W+2*tau)+rng.randint(0,20); R=rng.randint(-100,100)
    P=[rng.randint(-1000,1000) for _ in range(d)]
    X=[p+rng.randint(-W,W) for p in P for _ in range(rng.randint(1,8))]
    # strict integer interval in j; enumerating a bounded superset is exact here.
    J=set()
    for x in X:
        a=F(x+R-K-tau,K); b=F(x+R+2*K+tau,K)
        J.update(j for j in range(math.floor(a), math.ceil(b)+1) if a<j<b)
    assert len(J)<=5*d
    bs+=1
# Check full rational-value scale sets and the explicit dimension budget.
qs=0
for _ in range(100):
    d=rng.randint(1,3); B=rng.randint(2,3)
    c={F(p,q) for p in range(-B,B+1) for q in range(1,B+1)}
    xi=[F(rng.randint(-9,9))*F(2)**rng.randint(-30,30) for _ in range(d)]
    E={abs(sum((a*x for a,x in zip(t,xi)),F(0))) for t in product(c,repeat=d)}-{F(0)}
    L=rng.randint(0,70); alpha=F(2)**rng.randint(-10,10); beta=alpha*F(2)**L
    ell=rng.choice([1,2]); r=F(2)**rng.randint(-20,20)
    S=qualifying(E,alpha,beta,ell,r)
    budget=d*(8*(d+1)**2*math.log2(2*B)+2)
    assert len(S)<=budget+d*L
    assert len({log_floor(v) for v in E})<=budget
    qs+=1
print(f'PASS: {cs} exact rational counterexamples, {bs} exact block-packet models, {qs} full rational-value scale/bin models.')
print('These are mathematical model tests, not Lean kernel checks.')
