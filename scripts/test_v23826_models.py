#!/usr/bin/env python3
"""Exact arithmetic local-coset checks; not tests of Lean topology."""
from fractions import Fraction as Q
from collections import Counter
import json, random
rng = random.Random(23826)
checks = Counter()
def ck(name, truth):
    assert truth, name
    checks[name] += 1
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def vec(d): return tuple(Q(rng.randint(-50,50),rng.randint(1,11)) for _ in range(d))
def integer(d): return tuple(Q(rng.randint(-3,3)) for _ in range(d))
def in_box(x,c): return all(abs(a-b)<Q(1,3) for a,b in zip(x[0]+x[1],c[0]+c[1]))
def lattice(x): return all(v.denominator==1 for v in x[0]+x[1])
for p in range(4):
    for q in range(4):
        for _ in range(125):
            T=[[[rng.randint(-4,4) for j in range(p)] for i in range(p)] for k in range(q)]
            def B(x,y): return tuple(sum((T[k][i][j]*x[i]*y[j] for i in range(p) for j in range(p)),Q(0)) for k in range(q))
            def mul(a,b): return add(a[0],b[0]),add(add(a[1],b[1]),B(a[0],b[0]))
            def inv(a): return neg(a[0]),add(neg(a[1]),B(a[0],a[0]))
            a=(vec(p),vec(q)); l=(integer(p),integer(q)); b=mul(a,l)
            ck('right_translation_preserves_coset',lattice(mul(inv(a),b)))
            ck('right_translation_inverse',mul(b,inv(l))==a)
            ck('box_contains_center',in_box(a,a))
            ck('same_coset_box_injectivity',not in_box(b,a) or b==a)
            # Force points both inside one common box, not only near its center.
            def jitter(x): return tuple(v+Q(rng.randint(-3,3),10) for v in x)
            u=(jitter(a[0]),jitter(a[1])); v=(jitter(a[0]),jitter(a[1]))
            ck('both_points_in_box',in_box(u,a) and in_box(v,a))
            ck('two_point_injectivity',not lattice(mul(inv(u),v)) or u==v)
            l2=(integer(p),integer(q))
            ck('lattice_isolation',not in_box(l2,l) or l2==l)
for k in range(-100,101):
    ck('integer_gap',not abs(k)<1 or k==0)
print(json.dumps({'checks':dict(checks),'total':sum(checks.values()),'kernel_verified':False},indent=2))
