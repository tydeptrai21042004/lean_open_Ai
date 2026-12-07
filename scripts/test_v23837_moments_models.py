#!/usr/bin/env python3
"""Exact finite sign models; not Lean verification."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import Counter
rng=Random(23837)
counts=Counter()
def check(k,cond):
    assert cond,k
    counts[k]+=1
def n2(v): return sum(t*t for t in v)
def add(u,v): return tuple(a+b for a,b in zip(u,v))
def neg(u): return tuple(-a for a in u)
def vec(d): return tuple(F(rng.randint(-5,5),rng.randint(1,5)) for _ in range(d))
def signs(n): return product((-1,1),repeat=n)
def ssum(xs,s,d): return tuple(sum((sg*x[j] for sg,x in zip(s,xs)),F(0)) for j in range(d))
def moment(xs,k,d): return sum((n2(ssum(xs,s,d))**k for s in signs(len(xs))),F(0))/2**len(xs)
for _ in range(200):
    d=rng.randint(1,4);u,v=vec(d),vec(d);a,b=n2(u),n2(v)
    check('pair6',(n2(add(u,v))**3+n2(add(u,neg(v)))**3)/2 <= a**3+15*a*a*b+15*a*b*b+b**3)
    check('pair8',(n2(add(u,v))**4+n2(add(u,neg(v)))**4)/2 <= a**4+28*a**3*b+70*a*a*b*b+28*a*b**3+b**4)
for _ in range(100):
    d=rng.randint(1,4);xs=[vec(d) for _ in range(rng.randint(0,6))]
    a=sum(map(n2,xs),F(0));
    for k,c in [(1,1),(2,3),(3,15),(4,105)]:check(f'moment{2*k}',moment(xs,k,d)<=c*a**k)
    v=vec(d)
    for k in (3,4):
        exp=sum(((n2(add(ssum(xs,s,d),v))**k+n2(add(ssum(xs,s,d),neg(v)))**k)/2 for s in signs(len(xs))),F(0))/2**len(xs)
        check('symmetry',exp==moment(xs+[v],k,d))
for _ in range(100):
    d=rng.randint(1,3);i,p=rng.randint(0,4),rng.randint(0,4);xs=[[vec(d) for _ in range(p)] for _ in range(i)]
    a=sum((n2(v) for row in xs for v in row),F(0));m=F(0)
    for s in signs(p):m+=moment([ssum(row,s,d) for row in xs],4,d)
    m/=2**p
    check('double8',m<=11025*a**4)
for _ in range(100):
    n=rng.randint(1,8);m=rng.randint(1,6);a=[F(rng.randint(0,5),rng.randint(1,5)) for _ in range(n)];A=sum(a)
    f=[[a[j]*F(rng.randint(0,3)) for j in range(n)] for _ in range(m)]
    C=F(81)
    check('scaled sum fourth',sum(sum(row)**4 for row in f)/m<=C*A**4)
    if A:check('Jensen fourth',all((sum(a[j]/A*(row[j]/a[j] if a[j] else 0) for j in range(n)))**4<=sum(a[j]/A*(row[j]/a[j] if a[j] else 0)**4 for j in range(n)) for row in f))
# All-zero and empty stack cases are included explicitly.
for n in (0,1,4):
    xs=[(F(0),)]*n
    check('zero',moment(xs,4,1)==0)
print(dict(counts));print('PASS:',sum(counts.values()),'exact-rational assertions')
