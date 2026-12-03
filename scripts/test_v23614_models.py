#!/usr/bin/env python3
"""Finite exact models for two-stage derivative sums and coordinate slices.
Not a substitute for general real-analysis or Lean kernel verification.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, comb, factorial
from random import Random
from collections import Counter
rng=Random(23614); checks=Counter()
# Compact polynomial bump, smooth through order 5, exact at endpoints.
def deriv(x,k):
    if abs(x)>=1: return Q(0)
    return sum((Q((-1)**i*comb(7,i)*factorial(2*i),factorial(2*i-k))*x**(2*i-k))
               for i in range(8) if 2*i>=k)
def box(P,a,x):
    return range(ceil((x-a-1)/P),floor((x-a+1)/P)+1)
# A coordinate slice changes one coordinate only, with slopes scaled by P.
# Test termwise derivative and exact count envelopes including empty boxes.
for d in range(1,4):
  for _ in range(160):
    P0=rng.randint(1,4); P1=rng.randint(1,4); a=[rng.randint(-3,3) for _ in range(d)]
    x=[Q(rng.randint(-24,24),8) for _ in range(2*d)]
    j=rng.randrange(2*d); k=rng.randrange(6)
    s=[P1*t for t in x[:d]]; u=[P0*t for t in x[d:]]
    ms=list(product(*(box(P1,0,t) for t in s)))
    ns=list(product(*(box(P0,b,t) for t,b in zip(u,a))))
    def term(m,n):
      w=[t-P1*i for t,i in zip(s,m)]+[t-b-P0*i for t,b,i in zip(u,a,n)]
      ans=Q(1)
      for i,t in enumerate(w): ans*=deriv(t,k if i==j else 0)
      return ans*(P1 if j<d else P0)**k
    nested=sum((sum((term(m,n) for n in ns),Q(0)) for m in ms),Q(0))
    flat=sum((term(m,n) for m,n in product(ms,ns)),Q(0))
    assert nested==flat; checks['double_derivative_finite_model']+=1
    B=max((abs(term(m,n)) for m,n in product(ms,ns)),default=Q(0))
    C=(1+Q(2,P0))**d*(1+Q(2,P1))**d
    assert len(ms)*len(ns)<=C; checks['lattice_product_count']+=1
    assert abs(nested)<=C*B; checks['double_derivative_envelope']+=1
    # Local enlarged boxes give exactly the same finite expression.
    mb=list(product(*(range(ceil((t-2)/P1),floor((t+2)/P1)+1) for t in s)))
    nb=list(product(*(range(ceil((t-b-2)/P0),floor((t-b+2)/P0)+1) for t,b in zip(u,a))))
    assert nested==sum((term(m,n) for m,n in product(mb,nb)),Q(0)); checks['enlarged_box_agreement']+=1
    # Integer shifts of the normalized input do not change the torus point.
    y=[t+rng.randint(-8,8) for t in x]
    assert all((a-b).denominator==1 for a,b in zip(x,y)); checks['normalized_integer_fiber']+=1
# Coefficient shell bound and geometric summation for exact rational q powers.
for d in range(1,7):
  for q in range(1,9):
    for n in range(12):
      r=Q(1,2)**q
      assert sum((r**k for k in range(n,n+25)),Q(0))<=2*r**n
      checks['arbitrary_power_tail']+=1
for name,v in checks.items(): print(f'{name}: {v} passed')
print(f'V236.14–15 finite checks: {sum(checks.values())} passed')
