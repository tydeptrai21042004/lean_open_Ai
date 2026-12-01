#!/usr/bin/env python3
"""Finite exact model regressions for V236.8.1–V236.8.2, not kernel proofs."""
from fractions import Fraction as F
from random import Random
from math import comb, factorial
from itertools import product
from collections import defaultdict
r = Random(23681)
counts = defaultdict(int)

def eval_der(p,k,x):
    return sum((p[j]*F(factorial(j),factorial(j-k)))*x**(j-k) for j in range(k,len(p)))

def mul_poly(p,q):
    h=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): h[i+j]+=a*b
    return h

for _ in range(100):
    f=[F(r.randint(-5,5),r.randint(1,5)) for _ in range(6)]
    g=[F(r.randint(-5,5),r.randint(1,5)) for _ in range(6)]
    x=F(r.randint(-5,5),3); N=10; A=F(r.randint(1,4))
    df=[eval_der(f,k,x) for k in range(N+1)]
    dg=[eval_der(g,k,x) for k in range(N+1)]
    M=max(abs(t)/A**k for k,t in enumerate(df)); K=max(abs(t)/A**k for k,t in enumerate(dg))
    p=mul_poly(f,g)
    for k in range(N+1):
        actual=eval_der(p,k,x)
        assert actual==sum(comb(k,i)*df[i]*dg[k-i] for i in range(k+1))
        assert abs(actual)<=M*K*(k+1)*(2*A)**k
        counts['leibniz_cases']+=1

# Exact finite Fourier polynomial slice identity. Haar integration of an
# integer character selects its zero-frequency coefficient. 2πi is factored
# out of the formal derivatives; no analytic integration theorem is tested.
for _ in range(100):
    coeff={v:F(r.randint(-7,7),r.randint(1,6)) for v in product(range(-2,3),repeat=3)}
    for j in range(3):
        v=tuple(r.randint(-2,2) for _ in range(3)); k=v[j]; m=r.randint(0,8)
        deriv_coeff={u:a*u[j]**m for u,a in coeff.items()}
        # first select the coordinate frequency, then remaining frequencies
        sliced={u[:j]+u[j+1:]:a for u,a in deriv_coeff.items() if u[j]==k}
        assert sliced[v[:j]+v[j+1:]]==k**m*coeff[v]
        counts['fourier_slice_cases']+=1

# Large coordinate and pointwise-to-shell decay comparison, with zero mode.
for d in range(6):
    for _ in range(100):
        v=tuple(r.randint(-10000,10000) for _ in range(d)); q=max(map(abs,v),default=0)
        n=(1+q).bit_length()-1; M=F(7,3); M0=F(11,5); m=d+1
        D=M0+M*2**m
        if n:
            assert q>=2**(n-1)>0
            assert M/F(q**m)<=D/F((2**n)**m)
        else:
            assert q==0 and M0<=D
        counts['coordinate_shell_cases']+=1
for k,v in counts.items(): print(f'{k}: {v} passed')
print(f'V236.8.1–V236.8.2 finite model checks: {sum(counts.values())} passed')
