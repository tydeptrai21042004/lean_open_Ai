#!/usr/bin/env python3
"""Finite exact-rational diagnostics for common spatial inputs, not Lean proofs."""
from fractions import Fraction as F
from random import Random
from collections import Counter
rng = Random(23838)
counts = Counter()

def check(name, condition):
    assert condition, name
    counts[name] += 1

def norm2(x): return sum(v*v for v in x)
def sub(x,y): return [a-b for a,b in zip(x,y)]
def restrict(x,U): return [v if i in U else F(0) for i,v in enumerate(x)]
def cells(d):
    w = 2**(4-d)
    return [set(range(i,i+w)) for i in range(0,16,w)]
def proj(x,phi,d):
    y=[F(0)]*16
    for C in cells(d):
        den=sum(phi[i]**2 for i in C)
        if den:
            c=sum(phi[i]*x[i] for i in C)/den
            for i in C: y[i]=c*phi[i]
    return y

def run(x,phis,d):
    for phi in phis: x=proj(x,phi,d)
    return x

for case in range(200):
    m=rng.randrange(1,4)
    phis=[[F(rng.randrange(-3,4)) for _ in range(16)] for _ in range(m)]
    z=[F(rng.randrange(-5,6),rng.randrange(1,5)) for _ in range(16)]
    grid=sorted(rng.choices(range(5),k=rng.randrange(2,7)))
    N=len(grid)-1
    J=[j for j in range(N) if rng.randrange(3)]
    U=[set().union(*(C for C in cells(grid[j]) if rng.randrange(2))) for j in range(N)]
    S=set().union(*(U[j] for j in J))
    v=rng.randrange(grid[0]+1)
    V=set().union(*(C for C in cells(v) if C&S))
    X=restrict(z,S)
    check('common_support_and_hull',S<=V and all(U[j]<=S for j in J))
    check('restriction_energy',norm2(X)<=norm2(restrict(z,V))<=norm2(z))
    charged=F(0)
    for j in J:
        r,t=grid[j:j+2]
        A=restrict(sub(run(z,phis,t),run(z,phis,r)),U[j])
        B=restrict(sub(run(X,phis,t),run(X,phis,r)),U[j])
        check('common_input_locality',A==B)
        check('restricted_jump_energy',norm2(B)<=norm2(sub(run(X,phis,t),run(X,phis,r))))
        charged+=norm2(A)
    full=sum(norm2(sub(run(X,phis,t),run(X,phis,r))) for r,t in zip(grid,grid[1:]))
    L=1+N.bit_length() # 1+ceil(log2(N+1))
    C=m*m*L**(2*(m-1))
    check('grid_variation',full<=C*norm2(X))
    check('common_input_grid_charge',charged<=full<=C*norm2(restrict(z,V)))
    # Later removal of arbitrary selected uses does not change X, or its value on retained uses.
    keep=[j for j in J if rng.randrange(2)]
    check('subsequent_cuts',sum(norm2(restrict(sub(run(z,phis,grid[j+1]),run(z,phis,grid[j])),U[j])) for j in keep)<=charged)
print(dict(counts))
print('PASS:',sum(counts.values()),'assertions across 200 cases')
