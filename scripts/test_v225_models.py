#!/usr/bin/env python3
"""Independent exact arithmetic checks; these do not check Lean proofs."""
from fractions import Fraction as F
from random import Random
r=Random(225)
def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def smul(c,a): return tuple(c*x for x in a)
def project(x, atoms):
    basis=[]
    for a in atoms:
        u=a
        for b in basis: u=sub(u,smul(dot(u,b)/dot(b,b),b))
        if dot(u,u): basis.append(u)
    p=tuple(F(0) for _ in x)
    for b in basis: p=add(p,smul(dot(x,b)/dot(b,b),b))
    return p
checks=0
for _ in range(300):
    dim=r.randrange(1,7)
    atoms=[tuple(F(r.randrange(-2,3)) for _ in range(dim)) for _ in range(12)]
    x=tuple(F(r.randrange(-3,4)) for _ in range(dim))
    rho=F(1,2)
    K2=max([F(1)]+[dot(a,a) for a in atoms])
    picked=[]; p=project(x,picked)
    while True:
        bad=next((a for a in atoms if abs(dot(sub(x,p),a))>rho),None)
        if bad is None: break
        picked.append(bad); q=project(x,picked)
        assert dot(q,q)-dot(p,p)==dot(sub(q,p),sub(q,p))
        assert dot(q,q)-dot(p,p)>=rho*rho/K2
        p=q
    assert len(picked)*rho*rho/K2<=dot(x,x)
    assert all(abs(dot(sub(x,p),a))<=rho for a in atoms)
    checks+=1
for _ in range(500):
    f=[F(r.randrange(-4,5)) for _ in range(4)]
    n=r.randrange(25); slots=[r.randrange(4) for _ in range(n)]
    d=[F(r.randrange(-5,6),r.randrange(1,5)) for _ in range(n)]
    v=f[:]; prod=lambda a: __import__('math').prod(a)
    def one(v,i,x): return prod(x if j==i else v[j] for j in range(4))
    def two(v,i,j,x,y): return F(0) if i==j else prod(x if k==i else y if k==j else v[k] for k in range(4))
    total=F(0)
    for t in range(n):
        total+=sum(two(v,slots[u],slots[t],d[u],d[t]) for u in range(t))
        v[slots[t]]-=d[t]
    rem=prod(v)+sum(one(v,slots[u],d[u]) for u in range(n))
    assert rem==prod(v)+sum(one(v,i,f[i]-v[i]) for i in range(4))
    assert prod(f)==rem+total
    checks+=1
for _ in range(500):
    f,p,p1,g,q,q1=[F(r.randrange(-10,11),r.randrange(1,5)) for _ in range(6)]
    b=F(r.randrange(-10,11),r.randrange(1,5)); B=lambda x,y:b*x*y
    assert abs(B(p,q)-B(f,g))<=abs(B(f-p,g))+abs(B(p,g-q))
    assert abs(B(f-p,g-q))<=abs(B(f,g-q))+abs(B(p,g-q))
    e=max(abs(B(x,y)-B(f,g)) for x in (p,p1) for y in (q,q1))
    assert abs(B(p-p1,q-q1))<=4*e
    checks+=1
print(f'{checks} independent exact-arithmetic model checks passed; no kernel certification.')
