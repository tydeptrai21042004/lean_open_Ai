#!/usr/bin/env python3
"""Exact-rational checks of the fundamental domain; not kernel proofs."""
from fractions import Fraction as Q
from collections import Counter
import json, random, math
rng=random.Random(23825); counts=Counter()
def check(name, ok):
    assert ok, name
    counts[name]+=1
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def floor(x): return tuple(math.floor(a) for a in x)
def vec(d): return tuple(Q(rng.randint(-80,80),rng.randint(1,13)) for _ in range(d))
def ints(d): return tuple(rng.randint(-20,20) for _ in range(d))
for p in range(5):
    for q in range(4):
        for _ in range(100):
            T=[[[rng.randint(-6,6) for j in range(p)] for i in range(p)] for k in range(q)]
            def B(x,y): return tuple(sum((T[k][i][j]*x[i]*y[j] for i in range(p) for j in range(p)),Q(0)) for k in range(q))
            def mul(a,b): return (add(a[0],b[0]),add(add(a[1],b[1]),B(a[0],b[0])))
            def inv(a): return (neg(a[0]),add(neg(a[1]),B(a[0],a[0])))
            def rep(a):
                m=floor(a[0]); u=sub(a[1],B(a[0],m)); n=floor(u)
                return sub(a[0],m),sub(u,n)
            a=vec(p),vec(q); l=ints(p),ints(q); b=mul(a,l); c=rep(a)
            check('half_open_bounds',all(0<=x<1 for x in c[0]+c[1]))
            check('coset_membership',all(Q(x).denominator==1 for x in sum(mul(inv(a),c),())))
            check('lattice_translation_invariance',rep(b)==c)
            check('idempotence',rep(c)==c)
            check('closed_box_membership',all(0<=x<=1 for x in c[0]+c[1]))
            # Distinct representatives cannot become equal by an integer-coordinate translate.
            d=mul(c,l)
            check('uniqueness_under_translation',not all(0<=x<1 for x in d[0]+d[1]) or d==c)
for den in range(1,19):
    for i in range(den):
        for k in range(-3,4):
            x=Q(i,den); y=x+k
            check('integer_gap',not (0<=y<1) or x==y)
print(json.dumps({'checks':dict(counts),'total':sum(counts.values()),'kernel_verified':False},indent=2))
