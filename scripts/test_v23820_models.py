#!/usr/bin/env python3
"""Exact arithmetic checks of clipping, periodic extension and interval cube counting.
These tests are not Lean proofs or evidence of a successful kernel build.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

counts = Counter()
def check(name, condition):
    assert condition, name
    counts[name] += 1

def sq(z): return z[0]**2 + z[1]**2
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(t,z): return tuple(t*x for x in z)
# Rational points on the unit circle (Pythagorean parametrization).
directions = [(Q(1),Q(0)),(Q(-1),Q(0))] + [( (1-t*t)/(1+t*t), 2*t/(1+t*t)) for t in (Q(i,7) for i in range(-14,15))]
for u in directions:
    for r in (Q(0),Q(1,4),Q(1),Q(5,4),Q(3),Q(10)):
        z=scale(r,u); p=scale(min(r,1),u)
        check('clip_unit', sq(p)<=1)
        check('clip_displacement', sq(sub(z,p))==max(r-1,0)**2)
        for v in directions:
            for s in (Q(0),Q(1,3),Q(2,3),Q(1)):
                w=scale(s,v)
                check('clip_error', sq(sub(w,p))<=4*sq(sub(w,z)))
                # In fact projection onto the disk is nonexpansive toward w.
                check('clip_stronger_error', sq(sub(w,p))<=sq(sub(w,z)))
# Exact open-cell sampling, excluding the endpoints as in the integral proof.
for L in range(1,41):
    for j in range(16*L):
        for t in (Q(1,7),Q(1,2),Q(6,7)):
            x=(j+t)/L
            rep=x if x<=15 else x-16
            check('periodic_support', (0<=rep<1)==(j<L))
            check('periodic_values', (rep**2 if 0<=rep<1 else 0)==(x**2 if j<L else 0))
# A supported integer cube has range equal to the sum of absolute increments.
# Exhaustive no-wrap check for small meshes by enumerating all x and signed lifts
# of the three first-order vertices in the support.
for L in range(1,12):
    total=0
    for x,y1,y2,y3 in product(range(L),repeat=4):
        h=(y1-x,y2-x,y3-x)
        vertices=[x+sum(b*a for b,a in zip(bits,h)) for bits in product((0,1),repeat=3)]
        inside=all(0<=v<L for v in vertices)
        cyclic=all(0<=v%(16*L)<L for v in vertices)
        check('no_wrap',inside==cyclic)
        check('vertex_range',max(vertices)-min(vertices)==sum(map(abs,h)))
        total+=inside
    check('indicator_count',3*total==L**4+2*L**2)
    den=Q(total,(16*L)**4)
    limit=Q(1,3*16**4)
    check('indicator_limit_error',den-limit==Q(2,3*16**4*L**2))
    for c in (Q(0),Q(1,3),Q(3,4),Q(1),Q(-1)):
        numerator=den*c**8
        check('constant_ratio',numerator/den==c**8)
print(json.dumps({'checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
