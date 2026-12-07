#!/usr/bin/env python3
"""Finite exact-rational diagnostics for first-crossing hull cuts, not Lean verification."""
from fractions import Fraction as F
from random import Random
from collections import Counter
import json

rng = Random(23833)
checks = Counter()
def check(name, condition):
    assert condition, name
    checks[name] += 1

def run(n, hulls, masses, T, U):
    # Points are unit-mass leaves. Intervals represent whole cells, including
    # branches without a use. Each score is the original cell average.
    cells = [(d,k) for d in range(n+1) for k in range(2**d)]
    def block(i):
        d,k=i; w=2**(n-d); return range(k*w,(k+1)*w)
    def anc(j,i):
        return j[0] <= i[0] and i[1]//2**(i[0]-j[0]) == j[1]
    scores = [{i: F(sum(f[x] for x in block(i)),len(block(i))) for i in S}
              for S,f in zip(hulls,masses)]
    def partial(a,i): return max((v for j,v in a.items() if anc(j,i)),default=F(0))
    def full(a,x): return max((v for j,v in a.items() if x in block(j)),default=F(0))
    bad = {i for i in cells if any(partial(a,i)>T for a in scores)
           or sum(partial(a,i) for a in scores)>U}
    cuts = {i for i in bad if not any(j!=i and anc(j,i) for j in bad)}
    retained = {i for i in cells if not any(anc(j,i) for j in bad)}
    check('removed_iff_first_crossing', all((i not in retained)==any(anc(j,i) for j in cuts) for i in cells))
    cut_points = set(x for i in cuts for x in block(i))
    check('disjoint_first_roots', sum(len(block(i)) for i in cuts)==len(cut_points))
    kept_scores = [{i:v for i,v in a.items() if i in retained} for a in scores]
    events = set()
    for x in range(2**n):
        m = [full(a,x) for a in kept_scores]
        check('retained_caps_on_entire_root', all(v<=T for v in m) and sum(m)<=U)
        orig = [full(a,x) for a in scores]
        if any(v>T for v in orig) or sum(min(T,v) for v in orig)>U:
            events.add(x)
    check('common_cut_event_domination', cut_points <= events)
    check('common_cut_measure_charge', sum(len(block(i)) for i in cuts)<=len(events))
    # Weak L1 for a single fixed hull (including arbitrary sparse hulls).
    for a,f in zip(scores,masses):
        for t in (F(1,4), F(1), F(3), F(8)):
            high = {x for x in range(2**n) if full(a,x)>t}
            check('weak_l1', t*len(high)<=sum(f))
            first = {i for i,v in a.items() if v>t and not any(j!=i and anc(j,i) and w>t for j,w in a.items())}
            check('weak_l1_first_roots', high=={x for i in first for x in block(i)})

for _ in range(300):
    n=rng.randrange(0,6)
    cells=[(d,k) for d in range(n+1) for k in range(2**d)]
    G=rng.randrange(0,6)
    hulls=[{i for i in cells if rng.random()<0.65} for _ in range(G)]
    masses=[[rng.randrange(0,25) for _ in range(2**n)] for _ in range(G)]
    run(n,hulls,masses,F(rng.randrange(0,35),2),F(rng.randrange(0,75),2))
# Explicit zero/empty and stopped-descendant scenarios.
run(3,[],[],F(0),F(0))
run(3,[set()],[[0]*8],F(0),F(0))
run(3,[{(0,0),(1,0),(2,0),(3,0)}],[[32]+[0]*7],F(5),F(5))
run(2,[{(0,0)},{(1,0)},{(2,0)}],[[2]*4,[4]*4,[6]*4],F(10),F(7))
print(json.dumps({'cases':304,'checks':dict(checks),'total':sum(checks.values()),'status':'PASS','kernel_verified':False},indent=2))
