#!/usr/bin/env python3
"""Independent finite/arithmetic tests, not Lean elaboration or certification."""
from fractions import Fraction as F
from itertools import combinations, product
import random, json, math
rng=random.Random(200); counts={}
def tick(k): counts[k]=counts.get(k,0)+1
# Reverse-recursive block algorithm, matching v54GreedyBlocks.
for _ in range(600):
    ss=sorted(rng.sample(range(-60,61), rng.randrange(1,45)), reverse=True)
    w={s:rng.randrange(1,9) for s in ss}; cap=20; blocks=[]
    for s in reversed(ss):
        if blocks and w[s]+sum(w[t] for t in blocks[0])<=cap: blocks[0].insert(0,s)
        else: blocks.insert(0,[s])
    assert [s for b in blocks for s in b]==ss
    assert all(sum(w[s] for s in b)<=cap for b in blocks)
    assert all(sum(w[s] for s in b)>cap-8 for b in blocks[1:])
    assert all(min(a)>max(b) for a,b in zip(blocks,blocks[1:]))
    tick('ordered_counting_blocks')
# Every actual retained tuple is covered by pair or key sets, and each
# key belongs to one block. No assumption of disjoint key classes.
for _ in range(600):
    J,K=3,2; core=set(range(4)) if rng.randrange(2) else set(rng.sample(range(4),3))
    C={(b,i,k):set(rng.sample(range(5),rng.randrange(6))) for b,i,k in product(range(J),range(4),range(K))}
    own=lambda b,i:set.union(*(C[b,i,k] for k in range(K)))
    uncovered=covered=pairmass=keymass=total=0
    for b in range(J):
        tuples={tuple(rng.randrange(5) if i in core else 0 for i in range(4)) for _ in range(30)}
        total+=len(tuples)
        for a in tuples:
            if not all(a[i] in own(b,i) for i in core):
                uncovered+=1; continue
            covered+=1
            fut={i:[(c,k) for c in range(b+1,J) for k in range(K) if a[i] in C[c,i,k]] if i in core else [] for i in range(4)}
            pairs=sum(not fut[i] and not fut[j] for i,j in combinations(range(4),2))
            keys=sum(math.prod(len(fut[i]) for i in range(4) if i!=l) for l in range(4))
            assert pairs+keys>=1
            pairmass+=pairs;keymass+=keys
    assert total==uncovered+covered and covered<=pairmass+keymass
    tick('actual_occurrence_cover')
for _ in range(1000):
    h=F(rng.randint(1,50),rng.randint(1,50)); x=F(rng.randint(0,1000),rng.randint(1,30))
    K=math.ceil(x/h); assert 0<=K and x<=h*K<x+h
    tick('rational_ceiling')
for _ in range(600):
    d=rng.randrange(1,5); N,K,H=(rng.randrange(1,8) for _ in range(3)); h=F(1,rng.randrange(1,8))
    zeta=[F(rng.randrange(-100,101),rng.randrange(1,10)) for _ in range(d)]
    n=[rng.randint(-2*H*N,2*H*N) for _ in range(d)]; k=rng.randint(-2*H*K,2*H*K)
    delta=6*sum(a*b for a,b in zip(n,zeta))+h*k
    j=[-6*a for a in n]; assert max(map(abs,j))<=12*H*N
    assert delta+sum(a*b for a,b in zip(j,zeta))==h*k
    assert abs(h*k)<=2*h*H*K
    tick('anchor_reserve_identity')
print(json.dumps({'checks':counts,'total':sum(counts.values()),'lean_verified':False},indent=2))
