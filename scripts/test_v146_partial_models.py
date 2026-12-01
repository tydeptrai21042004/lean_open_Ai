#!/usr/bin/env python3
"""Finite/rational sanity checks for the new integration candidates.
These tests do NOT execute Lean or certify any theorem."""
from collections import Counter
from itertools import product, combinations
from fractions import Fraction as F
from random import Random
import json
rng = Random(146)
checks = Counter()
def check(name, value):
    assert value, name
    checks[name] += 1

def plus(A,B):
    return {a+b for a in A for b in B}
def diff(A,B):
    return {a-b for a in A for b in B}
def iter_sum(B,m):
    X={0}
    for _ in range(m): X=plus(X,B)
    return X
def pack(S,U):
    P=set()
    for x in sorted(S):
        if all(x-y not in U for y in P): P.add(x)
    return P

for _ in range(200):
    # Exact relabeling of distinct finite label sets; tuple multiplicities survive.
    A=[set(rng.sample(range(-100,101),5)) for i in range(3)]
    h=F(1,100)
    q=lambda x: 6*h*(F(x)//(6*h))
    E={s:set(rng.sample(list(product(*[sorted(a) for a in A])),rng.randrange(1,20))) for s in range(3)}
    Ep={s:{tuple(q(x) for x in t) for t in ts} for s,ts in E.items()}
    check('grid_count_transport',all(len(E[s])==len(Ep[s]) for s in E))
    check('grid_label_injectivity',all(len({q(x) for x in a})==len(a) for a in A))
    cap=rng.randrange(1,20)
    check('grid_sparse_mass',sum(len(t) for t in E.values() if len(t)<=cap)==sum(len(t) for t in Ep.values() if len(t)<=cap))

for _ in range(200):
    # Proper coloring c=a+b. For each endpoint pair, distinct ordered
    # color words have alternating sum equal to the endpoint difference.
    n=rng.randrange(2,7)
    R=set(rng.sample(range(n),rng.randrange(1,n+1)))
    edges={(a,b) for a in R for b in range(n) if rng.random()<.7}
    paths={}
    for a,w in product(R,repeat=2):
        words={(a+b,z+b,z+t,w+t) for z,b,t in product(R,range(n),range(n))
               if {(a,b),(z,b),(z,t),(w,t)}<=edges}
        paths[a,w]=words
        check('actual_color_word',all(c[0]-c[1]+c[2]-c[3]==a-w for c in words))
    # Any difference which has a walk has endpoints in the residual.
    covered={a for a in R if paths[a,a]}
    check('residual_endpoint_membership',covered<=(set(a for a,b in edges)))
    U={-1,0,1}; P=pack(diff(covered,covered),diff(U,U))
    check('difference_packing_cover',diff(covered,covered)<=plus(P,diff(U,U)))
    # Real-valued removal threshold, not an integer assumption.
    k=F(rng.randrange(1,7),3); S=set(range(rng.randrange(1,15))); R=S.copy(); pieces=[]
    while len(R)>=k:
        B=set(sorted(R)[:(-(-k.numerator//k.denominator))]); pieces.append(B); R-=B
    check('real_removal_budget',len(pieces)*k+len(R)<=len(S) and len(R)<k)

for _ in range(200):
    # Core/side count and disjoint block accounting on concrete tuples.
    E={s:{(a,b,a+b) for a in range(5) for b in range(5) if rng.random()<.4} for s in range(4)}
    A=set(rng.sample(range(5),rng.randrange(6)))
    w={s:max(sum(t[0]==a for t in E[s]) for a in range(5)) for s in E}
    N=sum(sum(t[0] in A for t in ts) for ts in E.values())
    check('side_incidence',N<=len(A)*sum(w.values()))
    check('side_partition',sum(sum(w[s] for s in block) for block in ({0,1},{2,3}))==sum(w.values()))
    Fset=set().union(*E.values()); pair={t[:2] for t in Fset}
    check('last_range_tuple_count',len(Fset)==len(pair) and sum(map(len,E.values()))<=4*len(Fset))
    anchors={t[0] for t in Fset}
    check('anchor_occurrence_count',sum(map(len,E.values()))<=4*len(anchors)*5)

for _ in range(200):
    # Actual Z, difference cover and minimizing X. Small enough for exact exhaustive search.
    B=set(rng.sample(range(0,25,5),rng.randrange(1,5)))
    A=set(rng.sample(sorted(B),rng.randrange(1,len(B)+1)))
    U={0}  # H=1 neighborhood, disjoint anchor translates; exact cover of B-B.
    P=diff(B,B); Z=plus(A,U)
    check('actual_Z_card',len(Z)==len(A)*len(U))
    check('actual_Z_expansion',diff(Z,B)<=plus(P,U))
    r=F(2*len(P),len(A))
    check('actual_Z_growth',len(diff(Z,B))<=r*len(Z))
    X=min((set(c) for k in range(1,len(Z)+1) for c in combinations(sorted(Z),k)),key=lambda x:F(len(diff(x,B)),len(x)))
    rX=F(len(diff(X,B)),len(X)); Y={min(X)}
    check('actual_minimal_growth',rX<=r and len(X)<=len(A)*len(Y))
    for m in (2,3):
        Bm=iter_sum(B,m); C=pack(Bm,U)
        check('negative_sumset_growth',len(diff(X,Bm))<=rX**m*len(X))
        check('actual_sumset_cover',Bm<=plus(C,U) and len(C)<=r**m*len(A))

for _ in range(200):
    # Actual dependent slab boxes with varying third fibers.
    U={-1,0,1}; centers1={0,4}; centers2={0,5}
    slab={p for p in product(plus(centers1,U),plus(centers2,U),range(-5,6)) if abs(sum(p))<=3 and rng.random()<.3}
    P={}
    for a,b in product(centers1,centers2):
        fiber={z for x,y,z in slab if x-a in U and y-b in U}
        P[a,b]=pack(fiber,U)
        check('local_fiber_cover',fiber<=plus(P[a,b],U))
    boxes={(a,b,c) for a,b in P for c in P[a,b]}
    K=max(map(len,P.values()))
    check('dependent_slab_budget',len(boxes)<=len(centers1)*len(centers2)*K)
    check('actual_slab_membership',all(any(all(x-y in U for x,y in zip(t,c)) for c in boxes) for t in slab))
    # A set with mutually disjoint box incidences injects into the boxes.
    used=set(); selected=[]
    for t in sorted(slab):
        fits={c for c in boxes if all(x-y in U for x,y in zip(t,c))}
        if fits and not fits & used: selected.append(t); used|=fits
    check('box_injection',len(selected)<=len(boxes))

print(json.dumps({'seed':146,'checks':dict(checks),'total':sum(checks.values()),'lean_kernel_verified':False},indent=2))
