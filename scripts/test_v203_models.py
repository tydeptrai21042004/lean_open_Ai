#!/usr/bin/env python3
"""Exact-arithmetic checks of finite constructions and sign corrections.
These checks test mathematical models, not the Lean proof bodies.
"""
from fractions import Fraction as Q
from math import ceil
from collections import Counter
import json, random
rng = random.Random(203)
counts = Counter()

def blocks(xs, w, cap):
    bs = []
    for x in reversed(xs):
        if bs and w[x] + sum(w[z] for z in bs[0]) <= cap:
            bs[0].insert(0, x)
        else:
            bs.insert(0, [x])
    return bs

def cut(xs, w, t):
    used = Q(0)
    for j, s in enumerate(xs):
        if used + w[s] > t:
            return xs[:j], xs[j:]
        used += w[s]
    return xs, []

def ceil_log2(x):
    assert x > 0
    k = 0
    while Q(2)**k < x:
        k += 1
    return k

for _ in range(1000):
    # Scales include zeros and are not consecutive. Normalize by M^2.
    xs = sorted(rng.sample(range(-500,501),rng.randrange(0,121)), reverse=True)
    M = rng.randrange(1,50)
    alpha = Q(1,rng.randrange(1,16)); delta = alpha/2
    w = {s:delta*M*M*Q(rng.randrange(0,101),100) for s in xs}
    L = max(Q(1),sum(w.values())/(M*M))
    bs = blocks(xs,w,alpha*M*M)
    assert [s for b in bs for s in b] == xs
    assert all(sum(w[s] for s in b) <= alpha*M*M for b in bs)
    assert all(sum(w[s] for s in b) > (alpha-delta)*M*M for b in bs[1:])
    assert len(bs) <= 3*L/alpha
    assert all(min(a)>max(b) for i,a in enumerate(bs) for b in bs[i+1:])
    assert sum(sum(w[s] for s in b) for b in bs)==sum(w.values())
    counts['ordered_block_partition_and_budget']+=1

for _ in range(1000):
    xs = sorted(rng.sample(range(-1000,1001),rng.randrange(40,121)),reverse=True)
    w = {s:Q(rng.randrange(0,11)) for s in xs}; cap = max(w.values())
    total = sum(w.values()); occ = [s for s in xs if w[s]>0]
    if total < 8*cap or cap == 0:
        continue
    a, tail = cut(occ,w,total/4)
    b, tail = cut(tail,w,total/4)
    c, f = cut(tail,w,total/4)
    ranges = [a,b,c,f]
    assert a+b+c+f==occ
    for V in ranges:
        assert sum(w[s] for s in V)>=total/8
        assert len(V)>=total/(8*cap)
    assert all(min(V)>max(U) for i,V in enumerate(ranges) for U in ranges[i+1:])
    counts['four_occupied_ranges']+=1

for _ in range(1000):
    d = rng.randrange(0,80); mu=Q(1,rng.randrange(1,500)); nu=Q(rng.randrange(1,500))
    x=(d+1)**2*nu/mu; Gamma=10**6*x
    k=ceil_log2(Gamma)
    assert Q(2)**k>=Gamma
    # Stronger exact integer bound: floor(log2(2+x)) is a lower bound on log2.
    logfloor=ceil_log2(2+x)
    if Q(2)**logfloor>2+x: logfloor-=1
    ell_lower=1+logfloor
    assert 2*k+1<=43*ell_lower
    B=set(rng.sample(range(-5000,5001),rng.randrange(1,100)))
    P=[]; rem=set(B)
    while rem:
        s=max(rem); P.append(s); rem={t for t in rem if abs(t-s)>k}
    assert all(abs(s-t)>k for i,s in enumerate(P) for t in P[i+1:])
    assert len(B)<=len(P)*(2*k+1)
    assert all(Q(2)**abs(s-t)>=Gamma for i,s in enumerate(P) for t in P[i+1:])
    # middle range between t and s implies the required ratio
    t=rng.randrange(-500,500); s=t+k+1+rng.randrange(0,20)
    C=set(range(t+1,t+k+1)); assert len(C)+1<=s-t and Q(2)**(s-t)>=Gamma
    counts['log_thinning_and_middle_gap']+=1

for _ in range(1000):
    L=Q(rng.randrange(1,100)); kap=Q(1,rng.randrange(1,100)); x=L/kap
    K=ceil(20480000*x**6)
    assert 1<=K and 5*x<=K and 20480000*x**5<=K<=20480001*x**6
    ps=[set(rng.sample(range(20),rng.randrange(0,8))) for _ in range(rng.randrange(0,10))]
    smallK=len(ps)+rng.randrange(0,6)
    padded=ps+[set()]*(smallK-len(ps))
    assert set().union(*ps)==set().union(*padded)
    labels=set(range(20)); R=labels-set().union(*ps)
    occ=[rng.randrange(0,20) for _ in range(100)]
    assert sum(a not in set().union(*padded) for a in occ)==sum(a in R for a in occ)
    counts['cover_budget_padding_and_residual']+=1

for _ in range(1200):
    mu=Q(1,rng.randrange(1,20)); nu=Q(rng.randrange(1,20)); R=Q(rng.randrange(1,100),rng.randrange(1,20))
    z=rng.choice([-1,1])*(mu*R+Q(rng.randrange(101),100)*(nu-mu)*R)
    zp=z+Q(rng.randrange(-100,101),100)*mu*R/2
    assert mu*R/2<=abs(zp)<=2*nu*R
    b,c,e=[Q(rng.randrange(-100,101),100)*mu*R/30 for _ in range(3)]
    assert abs(b)+abs(c)+abs(e)<=mu*R/10
    assert 9*mu*R/10<=abs(z-b+c-e)<=2*nu*R
    # Four signed edge residuals satisfy the same upper absolute bound.
    q=[rng.choice([-1,1])*nu*R*Q(rng.randrange(101),100) for _ in range(4)]
    assert abs(q[0]-q[1]+q[2]-q[3])<=4*nu*R
    counts['signed_annular_margins_and_cancellation']+=1

# Exact admissible negative residual example: d=0, cores 0,1,2,
# excluded role 3, one tuple (1,1,1), R=1, mu=1, nu=6.
res=sum((i-3) for i in range(3))
assert res==-6 and 1<=abs(res)<=6 and not (1<=res<=6)
counts['negative_annular_statement_regression']+=1
print(json.dumps({'checks':dict(counts),'total':sum(counts.values()),'kernel_verified':False},indent=2))
