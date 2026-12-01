#!/usr/bin/env python3
"""Exact finite model checks, not Lean kernel verification or a proof of Lemma 9.1."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng = Random(117)
counts = dict(blocks=0, colored_graphs=0, paths=0, divisor=0)
# Match V54's right-to-left recursion on ascending integer scale indices.
for _ in range(600):
    n=rng.randrange(0,100); cap=rng.randrange(1,60); delta=rng.randrange(0,cap+1)
    weights=[rng.randrange(delta+1) for _ in range(n)]
    blocks=[]
    for s in reversed(range(n)):
        if blocks and weights[s]+sum(weights[x] for x in blocks[0])<=cap:
            blocks[0].insert(0,s)
        else: blocks.insert(0,[s])
    assert [s for b in blocks for s in b]==list(range(n))
    assert all(sum(weights[s] for s in b)<=cap for b in blocks)
    assert all(sum(weights[s] for s in b)>cap-delta for b in blocks[1:])
    counts['blocks']+=1
# A Latin-square tuple model provides pair uniqueness for 3 roles;
# this test intentionally does not require the annular or gap hypotheses.
for _ in range(600):
    M=rng.randrange(2,18); L=rng.randrange(1,8); S=range(12)
    pairs={s:set() for s in S}
    for u,v in product(range(M),repeat=2):
        if rng.random()<.6:
            for s in rng.sample(list(S),rng.randrange(1,L+1)):
                pairs[s].add((u,v,(u+v)%M))
    use=rng.sample(list(S),rng.randrange(1,13)); union=set().union(*(pairs[s] for s in use))
    graph={(u,v):c for u,v,c in union}
    assert len(graph)==len(union)
    assert len({(u,c) for (u,v),c in graph.items()})==len(graph)
    assert len({(v,c) for (u,v),c in graph.items()})==len(graph)
    assert sum(len(pairs[s]) for s in use)<=L*len(graph)
    counts['colored_graphs']+=1
# Exact arithmetic on four annular equations with a common error bound.
for _ in range(3000):
    i,j,k,l=rng.sample(range(4),4); A=i-l; B=j-l; C=k-l
    u,z,w,v,t=[F(rng.randrange(-50,51),rng.randrange(1,10)) for _ in range(5)]
    d=rng.randrange(0,5); H=rng.randrange(1,10)
    zeta=[F(rng.randrange(-10,11),rng.randrange(1,8)) for _ in range(d)]
    ns=[[rng.randrange(-H,H+1) for _ in range(d)] for _ in range(4)]
    shift=lambda n:sum((a*b for a,b in zip(n,zeta)),F(0))
    e=[F(rng.randrange(1,50),10) for _ in range(4)]
    cs=[(r-A*a-B*b-36*shift(n))/C for r,a,b,n in zip(e,[u,z,z,w],[v,v,t,t],ns)]
    n=[a-b+c-d for a,b,c,d in zip(*ns)]
    q=cs[0]-cs[1]+cs[2]-cs[3]
    lhs=A*(u-w)+C*q+36*shift(n)
    assert lhs==e[0]-e[1]+e[2]-e[3]
    assert all(abs(a)<=4*H for a in n)
    assert abs(lhs)<=4*max(e)
    counts['paths']+=1
for i,l in product(range(4),repeat=2):
    if i==l: continue
    A=i-l; m=6//A
    assert A*m==6 and abs(m)<=6 and abs(A)>=1
    counts['divisor']+=1
print(counts, 'total',sum(counts.values()))
