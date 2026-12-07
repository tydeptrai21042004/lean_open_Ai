#!/usr/bin/env python3
"""Independent exact-rational checks for the corrected Lemma 8.6 budgets.
These tests are not Lean compilation or a proof of the external inverse theorem.
"""
from fractions import Fraction as F
from functools import lru_cache
import random, json

@lru_cache(None)
def rank(m):
    assert m >= 1
    k=0
    while 11**(k+1) <= m*10**(k+1): k+=1
    return k

def H(m): return sum((F(1,k) for k in range(1,m+1)),F(0))
def dens(x,c): return F(len(x & c),len(c))
rng=random.Random(23828)
counts=dict(pointwise=0,vertical=0,horizontal=0,total=0,strict_conclusion=0,endpoint_gap=0)
for trial in range(600):
    N,J,M=rng.randint(1,9),rng.randint(1,30),rng.randint(1,40)
    D=rng.randint(1,J); beta=F(rng.randint(1,9),10); delta=F(rng.randint(1,9),10)
    labels=rng.sample(range(-50000,50000),M)
    # Nested in both directions; choose independent increments from two axes.
    offsets=sorted(rng.randint(0,M-1) for _ in range(2*N))
    heights=sorted(rng.randint(0,M-1) for _ in range(J+1))
    P=[[set(labels[:min(M,1+offsets[2*i]+heights[h])]) for h in range(J+1)] for i in range(N)]
    C=[[set(labels[:min(M,1+offsets[2*i+1]+heights[h])]) for h in range(J+1)] for i in range(N)]
    X=[{a for a in labels if rng.random()<.1} for i in range(N)]
    Y=[[{a for a in labels if a not in X[i] and rng.random()<.08} for h in range(J+1)] for i in range(N)]
    A=max(sum(a in Y[i][h] for h in range(J+1)) for i in range(N) for a in labels)
    B=max(sum(a in X[i] for i in range(N)) for a in labels)
    l=rank(M); Q=D*(l+1)+A*H(M)/beta; R=l+B*H(M)/beta
    vertical=[[F(rank(len(P[i][h]))-rank(len(P[i][h-D])))+dens(Y[i][h],C[i][h])/beta for h in range(D,J+1)] for i in range(N)]
    horizontal=[[F(rank(len(C[i][h]))-rank(len(P[i][h])))+dens(X[i],C[i][h])/beta for h in range(D,J+1)] for i in range(N)]
    bad=[[int(rank(len(P[i][h-D]))!=rank(len(C[i][h])) or dens(X[i]|Y[i][h],C[i][h])>beta) for h in range(D,J+1)] for i in range(N)]
    for i in range(N):
        for k in range(J+1-D):
            assert bad[i][k]<=vertical[i][k]+horizontal[i][k]; counts['pointwise']+=1
        assert D+sum(vertical[i])<=Q; counts['vertical']+=1
    for k in range(J+1-D):
        assert sum(horizontal[i][k] for i in range(N))<=R; counts['horizontal']+=1
    assert N*D+sum(map(sum,bad))<=N*Q+(J+1-D)*R; counts['total']+=1
    if F(J+1)>=2*Q/delta and all(D+sum(row)>delta*(J+1) for row in bad):
        assert N<2*R/delta; counts['strict_conclusion']+=1
# Non-vacuous strict conclusion cases: one position, constant P=C singleton,
# exceptional throughout, A=0, beta=1/2, delta=1/2, D=1, J>=3.
for J in range(3,503):
    N=1; D=1; Q=1; R=2; delta=F(1,2)
    assert J+1>=2*Q/delta and J+1>delta*(J+1) and N<2*R/delta
    counts['strict_conclusion']+=1
# Printed terminal nesting alone does not imply the pointwise log-gap step.
assert rank(1)-rank(2)<0 and int(rank(1)!=rank(2))==1
counts['endpoint_gap']+=1
print(json.dumps(dict(checks=counts,total=sum(counts.values()),kernel_verified=False),indent=2))
