#!/usr/bin/env python3
"""Exact rational checks of the raw-to-normalized threshold conversion.
Not a test of measure-theoretic null sets or of Lean elaboration.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

counts = Counter()
def check(name, condition):
    assert condition, name
    counts[name] += 1

# A positive denominator at most one can only increase a nonnegative raw cube.
# A relative-error margin then gives the conservative δ/2 threshold.
for d in [Q(1, k) for k in range(3, 100)]:
    check('threshold_power', (d/2)**8 <= d**8/2)
    for b in [Q(1,k) for k in range(1,40)]+[Q(1,3*16**4)]:
        for a in (d**8, 2*d**8, 3*d**8):
            check('normalization', a/b >= d**8)
            # Perturb the normalized limiting ratio within its allowed margin.
            for eps in (Q(0),d**8/8,d**8/4,d**8/2):
                r = a/b-eps
                check('eventual_margin', r >= d**8/2)
                check('inverse_threshold', r >= (d/2)**8)

# Exact cyclic cube for genuinely nonconstant real input on tiny intervals.
# Enumerate supported cubes by first-order vertices; all remaining vertices
# must be supported. For the discrete norm, divide by the indicator count.
vertices = list(product((0,1),repeat=3))
for L in range(1,6):
    cubes=[]
    for x,y1,y2,y3 in product(range(L),repeat=4):
        h=(y1-x,y2-x,y3-x)
        v=tuple(x+sum(i*j for i,j in zip(w,h)) for w in vertices)
        if all(0<=i<L for i in v): cubes.append(v)
    den=Q(len(cubes),(16*L)**4)
    check('denominator_probability', 0<den<=1)
    for f in product((Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)),repeat=L):
        # Integer encoding avoids costly rational multiplication in the inner loop.
        fs=tuple(int(2*x) for x in f)
        s=0
        for v in cubes:
            a=1
            for j in v: a*=fs[j]
            s+=a
        raw=Q(s,256*(16*L)**4)
        check('raw_nonnegative', raw>=0)
        check('raw_vs_normalized', raw<=raw/den<=1)

print(json.dumps({'checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
