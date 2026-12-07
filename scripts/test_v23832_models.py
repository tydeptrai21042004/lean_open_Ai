#!/usr/bin/env python3
"""Exact rational checks for sparse hull charging and coupled coefficient scaling.
These finite models do not check Lean elaboration or the short-block comparison.
"""
from fractions import Fraction as F
from random import Random

rng = Random(23832)
counts = dict(disjoint_piece_caps=0, joint_caps=0, sparse_charging=0, near_scaling=0)
for _ in range(500):
    n = rng.randrange(8, 65) * 8
    groups = rng.randrange(1, 7)
    a = [[F(0) for x in range(n)] for g in range(groups)]
    b = [[F(0) for x in range(n)] for g in range(groups)]
    mass = F(0)
    good_mass = F(0)
    for g in range(groups):
        # Disjoint good sets within each configuration; hulls may overlap across configurations.
        step = rng.randrange(1, 9)*8
        for lo in range(0, n-step+1, step):
            good = step*7//8
            u, v = F(rng.randrange(0, 15), 3), F(rng.randrange(0, 15), 5)
            mass += F(step,n)*u*v
            good_mass += F(good,n)*u*v
            for x in range(lo,lo+good):
                assert a[g][x] == 0 and b[g][x] == 0
                counts['disjoint_piece_caps'] += 1
                a[g][x], b[g][x] = u,v
    # Rational square-root cap: pick integer ceilings of square budgets.
    A = max(sum(a[g][x]**2 for g in range(groups)) for x in range(n))
    B = max(sum(b[g][x]**2 for g in range(groups)) for x in range(n))
    for x in range(n):
        prod = sum(a[g][x]*b[g][x] for g in range(groups))
        assert prod**2 <= A*B
        counts['joint_caps'] += 1
    assert mass <= F(8,7)*good_mass
    assert good_mass**2 <= A*B
    counts['sparse_charging'] += 2
    # P is a square so that the exact square-root scaling can be tested rationally.
    r = rng.randrange(1,100)
    P, G0, H, R = F(r*r), F(rng.randrange(0,20),3), F(rng.randrange(0,20),7), F(rng.randrange(1,10))
    assert (H/P)*F(8,7)*r*G0*R == F(8,7)*H*G0/r*R
    counts['near_scaling'] += 1
print(counts)
print(f"{sum(counts.values())} exact rational checks passed")
