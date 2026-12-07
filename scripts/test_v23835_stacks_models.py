#!/usr/bin/env python3
"""Exact rational model diagnostics, not Lean proof verification."""
from fractions import Fraction as F
import random, json
rng = random.Random(23835)
counts = dict(prefix=0, positions=0, grid_energy=0, base_energy=0, coupled_average=0, rolling=0)
def check(name, b):
    assert b, name
    counts[name] += 1
def blocks(k,b,n):
    if k == 0: return [] if n == 0 else [(b,1)]
    if n == 2**k: return [(b,n)]
    if n <= 2**(k-1): return blocks(k-1,b,n)
    return [(b,2**(k-1))]+blocks(k-1,b+2**(k-1),n-2**(k-1))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sc(s,a): return tuple(s*x for x in a)
def sq(a): return sum(x*x for x in a)
def proj(a,axis):
    # Rational rank-one orthogonal projection, with noncommuting axes.
    return sc(sum(x*y for x,y in zip(a,axis))/sq(axis),axis)
for k in range(8):
    b = rng.randrange(7)
    W = [tuple(F(rng.randrange(-15,16),rng.randrange(1,8)) for _ in range(3)) for _ in range(b+2**k+1)]
    for n in range(2**k+1):
        B=blocks(k,0,n)
        x=W[b]
        for a,l in B: x=add(x,sub(W[b+a+l],W[b+a]))
        check('prefix',x==W[b+n])
        check('positions',len(set(l for a,l in B))==len(B)<=k+1 and all(a+l<=n and a%l==0 and l&(l-1)==0 for a,l in B))
for _ in range(240):
    m=rng.randrange(5); N=rng.randrange(1,12); times=sorted(rng.randrange(12) for _ in range(N+1));
    axes=[(F(1),F(i+1)) for i in range(m)]; thresholds=[sorted(rng.sample(range(12),2)) for i in range(m)]
    def prod(t,x):
        for axis,(lo,hi) in zip(axes,thresholds):
            x= (F(0),F(0)) if t<lo else proj(x,axis) if t<hi else x
        return x
    x=(F(rng.randrange(-8,9),3),F(rng.randrange(-8,9),5));
    energy=sum(sq(sub(prod(t,x),prod(r,x))) for r,t in zip(times,times[1:]))
    L=1+N.bit_length()
    check('grid_energy',energy <= m*m*L**(2*max(0,m-1))*sq(x))
    check('base_energy',sq(prod(times[0],x))+energy <= (1+m*m*L**(2*max(0,m-1)))*sq(x))
    r,t=times[0],times[-1]; z0=(F(2),F(-1)); zr=x; zt=(F(-2,3),F(7,5))
    lhs=sq(sub(prod(t,sub(zt,z0)),prod(r,sub(zr,z0))))
    rhs=2*sq(sub(zt,zr))+2*sq(sub(prod(t,sub(zr,z0)),prod(r,sub(zr,z0))))
    check('rolling',lhs<=rhs)
    a=rng.randrange(1,7); w=[rng.randrange(1,12) for _ in range(a)]; w=[F(v,sum(w)) for v in w]
    D=[[tuple(F(rng.randrange(-7,8),rng.randrange(1,5)) for _ in range(2)) for _ in range(N)] for j in range(a)]
    avg=[tuple(sum(w[j]*D[j][i][d] for j in range(a)) for d in range(2)) for i in range(N)]
    check('coupled_average',sum(map(sq,avg))<=max(sum(map(sq,row)) for row in D))
print(json.dumps({'assertions_passed':sum(counts.values()),'categories':counts,'kernel_verified':False},indent=2))
