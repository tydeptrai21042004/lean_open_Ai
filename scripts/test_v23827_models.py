#!/usr/bin/env python3
"""Exact finite cases of Lemma 8.5, not Lean verification."""
from fractions import Fraction as Q
from itertools import product
import json, random

rng = random.Random(23827)
counts = dict(arbitrary_label_chains=0, sharp_examples=0, empty_time=0, harmonic_step_rational_identity=0)
def check(S, X, M):
    U = set().union(*S) if S else set()
    assert len(U) <= M
    assert all(x <= s for x, s in zip(X,S))
    assert all(s <= t for s,t in zip(S,S[1:]))
    A = max((sum(a in x for x in X) for a in U), default=0)
    H = sum((Q(1,k) for k in range(1,M+1)),Q(0))
    lhs = sum((Q(len(x),len(s)) for x,s in zip(X,S) if s),Q(0))
    assert lhs <= A*H
    code = dict(zip(sorted(U),rng.sample(range(M),len(U))))
    for s,x in zip(S,X):
        assert len({code[a] for a in s}) == len(s)
        assert len({code[a] for a in x}) == len(x)
    return lhs,A*H
for _ in range(3000):
    M = rng.randrange(1,35)
    U = rng.sample(range(-20000,20000),rng.randrange(1,M+1))
    T = rng.randrange(1,40)
    sizes = sorted(rng.randrange(1,len(U)+1) for _ in range(T))
    S = [set(U[:k]) for k in sizes]
    X = [{a for a in s if rng.random()<0.35} for s in S]
    check(S,X,M); counts['arbitrary_label_chains'] += 1
for M in range(1,101):
    for A in range(1,6):
        S = [set(range(1,k+1)) for k in range(1,M+1) for _ in range(A)]
        X = [{k} for k in range(1,M+1) for _ in range(A)]
        lhs,rhs = check(S,X,M); assert lhs == rhs
        counts['sharp_examples'] += 1
for M in range(1,51):
    assert check([],[],M)==(0,0); counts['empty_time']+=1
for n in range(1,2001):
    assert Q(n,n+1)-1 == -Q(1,n+1)
    counts['harmonic_step_rational_identity']+=1
print(json.dumps({'checks':counts,'total':sum(counts.values()),'kernel_verified':False},indent=2))
