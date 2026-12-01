#!/usr/bin/env python3
"""Exact finite regressions for V236.4–V236.6; not Lean verification."""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(2364)
counts = {'dyadic_partition': 0, 'finite_coefficient_tail': 0,
          'quadratic_derivative_bound': 0, 'separated_product': 0}

# Actual finite subsets of Z^d grouped by max-coordinate dyadic radius.
for d in range(1, 5):
    for R in range(1, 6):
        points = list(product(range(-R, R+1), repeat=d))
        shells = {}
        for v in points:
            n = (1 + max(map(abs, v))).bit_length() - 1
            shells.setdefault(n, []).append(v)
        assert sorted(v for S in shells.values() for v in S) == points
        for n, S in shells.items():
            assert all(2**n <= 1+max(map(abs,v)) < 2**(n+1) for v in S)
            assert len(S) <= (2*(2**(n+1)-2)+1)**d
        counts['dyadic_partition'] += 1

# Exact rational series with varying shell sizes. The retained partial sum
# and actual finite omitted coefficients are compared, not an infinite proof.
for _ in range(300):
    r = F(rng.randint(0, 5), 10)
    M = F(rng.randint(1, 20), 3)
    N = rng.randint(1, 12)
    K = rng.randrange(N+1)
    shells = []
    for n in range(N):
        size = rng.randint(1, 8)
        shells.append([M*r**n*F(rng.randint(-10,10),10*size) for _ in range(size)])
    full = sum(sum(s) for s in shells)
    kept = sum(sum(s) for s in shells[:K])
    tail = sum(abs(a) for s in shells[K:] for a in s)
    assert abs(full-kept) <= tail <= 2*M*r**K
    counts['finite_coefficient_tail'] += 1

for _ in range(300):
    a,b,x = [F(rng.randint(-100,100), rng.randint(1,15)) for _ in range(3)]
    A,B,R = abs(a)+F(1,7), abs(b)+F(1,11), abs(x)+F(1,13)
    assert abs(2*a*x+b) <= 2*A*R+B
    counts['quadratic_derivative_bound'] += 1

for _ in range(200):
    I,J = rng.randint(1,5), rng.randint(1,5)
    vals = lambda n: [[F(rng.randint(-9,9),rng.randint(1,5)) for _ in range(4)] for _ in range(n)]
    X,Y = vals(I), vals(J)
    def mul(xs):
        a=F(1)
        for x in xs: a*=x
        return a
    lhs = sum(map(mul,X))*sum(map(mul,Y))
    rhs = sum(mul(a*b for a,b in zip(u,v)) for u in X for v in Y)
    assert lhs == rhs
    counts['separated_product'] += 1

for k,v in counts.items(): print(f'{k}: {v} passed')
print(f'V236.4–V236.6 finite model checks: {sum(counts.values())} passed')
