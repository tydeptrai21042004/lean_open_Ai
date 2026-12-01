#!/usr/bin/env python3
"""Exact rational regression of the row-sum inequality, not a Lean certificate."""
from fractions import Fraction as F
from random import Random

rng = Random(233)
checks = 0

# Gaussian rationals. Each vector column is normalized by its l1 norm,
# so its squared l2 norm is <= 1. Rational unit complex phases give
# exact absolute values for the complex masses.
def add(x, y):
    return (x[0]+y[0], x[1]+y[1])
def mul(x, y):
    return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def normsq(x):
    return x[0]**2+x[1]**2

def check(rows, atoms, identical=False):
    vec = []
    weights = []
    lengths = []
    for t in range(atoms):
        if identical:
            v = [(F(1), F(0))] + [(F(0), F(0))]*(rows-1) if rows else []
            phase = (F(1), F(0))
        else:
            raw = [(rng.randint(-9,9),rng.randint(-9,9)) for _ in range(rows)]
            scale = max(1, sum(abs(x)+abs(y) for x,y in raw))
            v = [(F(x,scale), F(y,scale)) for x,y in raw]
            q = F(rng.randint(-5,5), rng.randint(1,5))
            phase = ((1-q*q)/(1+q*q), 2*q/(1+q*q))
        mass = F(rng.randint(0,8), rng.randint(1,7))
        weights.append((mass*phase[0], mass*phase[1]))
        lengths.append(mass)
        vec.append(v)
    assert all(sum(map(normsq,v)) <= 1 for v in vec)
    assert all(normsq(a)==m*m for a,m in zip(weights,lengths))
    out = [(F(0),F(0)) for _ in range(rows)]
    for a,v in zip(weights,vec):
        out = [add(x,mul(a,y)) for x,y in zip(out,v)]
    lhs = sum(map(normsq,out))
    rhs = sum(lengths)**2
    assert lhs <= rhs
    if identical and rows:
        assert lhs == rhs
    return 4 if identical and rows else 3

for rows in (0,1,2,4,8,16):
    for atoms in (0,1,2,3,8,16):
        for _ in range(30):
            checks += check(rows,atoms)
        checks += check(rows,atoms,True)
# Opposing phases with equal mass cancel exactly; variation is still 2.
assert add(mul((F(1),F(0)),(F(1),F(0))),mul((F(-1),F(0)),(F(1),F(0)))) == (0,0)
checks += 1
print(f'V233 atomic averaging: {checks} exact rational checks passed')
