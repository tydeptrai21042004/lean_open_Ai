#!/usr/bin/env python3
"""Exact finite regressions for V236.9–V236.9.2; not Lean/kernel checks."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from random import Random
from collections import Counter

rng=Random(23692)
counts=Counter()

def der(p,k,x):
    return sum((p[i]*Q(factorial(i),factorial(i-k))*x**(i-k) for i in range(k,len(p))),Q(0))

for _ in range(120):
    f=[Q(rng.randint(-8,8),rng.randint(1,7)) for _ in range(5)]
    g=[Q(rng.randint(-8,8),rng.randint(1,7)) for _ in range(6)]
    fg=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g): fg[i+j]+=a*b
    x=Q(rng.randint(-7,7),3)
    A=Q(rng.randint(1,6),2)
    df=[der(f,k,x) for k in range(10)]; dg=[der(g,k,x) for k in range(10)]
    M=max(abs(c)/A**k for k,c in enumerate(df)); K=max(abs(c)/A**k for k,c in enumerate(dg))
    for k in range(10):
        assert sum(comb(k,i) for i in range(k+1))==2**k
        v=der(fg,k,x)
        assert v==sum(comb(k,i)*df[i]*dg[k-i] for i in range(k+1))
        assert abs(v)<=M*K*(2*A)**k
        counts['sharp_Leibniz']+=1

# Formal character multiplication on finite trigonometric polynomials.
# Haar integration selects the zero frequency; 2*pi*i is factored out
# of derivatives. No analytic theorem is verified by this model.
for d in range(1,5):
    for _ in range(45):
        freqs=list(product(range(-2,3),repeat=d))
        a={v:Q(rng.randint(-9,9),rng.randint(1,6)) for v in freqs}
        for j in range(d):
            v=rng.choice(freqs); m=rng.randrange(1,10)
            k=v[j]; z=v[:j]+v[j+1:]
            def insert(t,y): return y[:j]+(t,)+y[j:]
            assert insert(k,z)==v
            coeff={u[:j]+u[j+1:]:c for u,c in a.items() if u[j]==k}
            diff={u[:j]+u[j+1:]:c*u[j]**m for u,c in a.items() if u[j]==k}
            assert coeff[z]==a[v] and diff[z]==k**m*a[v]
            if k:
                M=max(abs(c*u[j]**m) for u,c in a.items())
                assert abs(a[v])<=M/Q(abs(k)**m)
            counts['coordinate_Haar_selection']+=1

# Full finite shells in dimensions 0–3; random arbitrary exponents.
# This tests the max-coordinate shell convention and explicit envelope.
for d in range(4):
    for n in range(4):
        T=2**n
        shell=[v for v in product(range(-2*T,2*T+1),repeat=d)
               if T<=1+max(map(abs,v),default=0)<2*T]
        assert len(shell)<=(5*T)**d
        for q in (1,2,5,9):
            m=d+q; M0=Q(3,2); M=Q(7,3)
            D=M0+M*2**m
            mass=Q(0)
            for v in shell:
                r=max(map(abs,v),default=0)
                a=min(M0,M/Q(r**m)) if r else M0
                if n: assert r>=2**(n-1)
                assert a<=D/Q(T**m)
                mass+=a
            assert mass<=5**d*D/Q(T**q)
            counts['arbitrary_shell_exponent']+=1

for k,v in counts.items(): print(f'{k}: {v} passed')
print(f'V236.9–V236.9.2 finite checks: {sum(counts.values())} passed')
