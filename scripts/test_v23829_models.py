#!/usr/bin/env python3
"""Exact finite checks for real caps and rational denominator constructions.
No test here verifies elaboration, continuous analysis, or LSS existence.
"""
from fractions import Fraction as F
from math import prod, floor
from random import Random
from collections import Counter
r = Random(23829)
c = Counter()
def chk(kind, cond):
    assert cond, kind
    c[kind] += 1
# Exact base 11/10 floor log for rational M >= 1.
def rank(M):
    assert M >= 1
    p, k = F(1), 0
    while p * F(11,10) <= M:
        p *= F(11,10); k += 1
    return k
for _ in range(1000):
    M = F(r.randrange(10,1001),10)
    k = floor(M); lo, hi = rank(F(k)), rank(M)
    chk('floor_log_monotone',lo <= hi)
    chk('integer_cap',F(k) <= M < k+1)
    A,B = F(r.randrange(0,50),10),F(r.randrange(0,50),10)
    beta,delta = F(r.randrange(1,10),10),F(r.randrange(1,10),10)
    D = r.randrange(1,15); HM = sum((F(1,i) for i in range(1,k+1)),F(0))
    chk('absorption_cap',2*(D*(lo+1)+A*HM/beta)/delta <= 2*(D*(hi+1)+A*HM/beta)/delta)
    chk('conclusion_cap',2*(lo+B*HM/beta)/delta <= 2*(hi+B*HM/beta)/delta)
for d in range(6):
    for _ in range(200):
        H = r.randrange(2,101)
        a = [F(r.randint(-H,H),r.randint(1,H)) for _ in range(d*d)]
        P = prod(v.denominator for v in a)
        chk('denominator_bound',0 < P <= H**(d*d))
        for v in a:
            chk('integer_entries',(P*v).denominator == 1)
for m in range(12):
    for L in range(1,20):
        chk('prefix_power', L**(2*max(0,m-1)) <= L**(2*m))
print(dict(c)); print(f'{sum(c.values())} exact checks passed')
