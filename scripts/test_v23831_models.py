#!/usr/bin/env python3
"""Exact finite regression models for V238.31; not Lean proof checks."""
from collections import Counter
from fractions import Fraction as Q
import json, random
rng = random.Random(23831)
checks = Counter()
def check(kind, proposition):
    assert proposition, kind
    checks[kind] += 1

def energy(v): return sum(x*x for x in v)
for _ in range(1000):
    n = rng.randrange(0, 18)
    a,b,c = [[Q(rng.randrange(20),rng.randrange(1,12)) for _ in range(n)] for _ in range(3)]
    D = Q(rng.randrange(20),rng.randrange(1,12))
    ab = sum(x*y for x,y in zip(a,b))
    abc = sum(x*y*z for x,y,z in zip(a,b,c))
    check('group_pair_squared', ab*ab <= energy(a)*energy(b))
    check('group_three_squared', (D*abc)**2 <= D**2*energy(a)*energy(b)*energy(c))
    signed = sum(rng.choice([-1,1])*D*x*y*z for x,y,z in zip(a,b,c))
    check('actual_group_sum_squared', signed**2 <= D**2*energy(a)*energy(b)*energy(c))
for _ in range(1000):
    C = Q(rng.randrange(1,30),rng.randrange(1,10))
    a = C*Q(rng.randrange(-20,21),20)
    b = C*Q(rng.randrange(-100,101),20)
    check('frozen_flag', int(abs(b)>2*C) <= (b-a)**2/C**2)
for _ in range(400):
    # Use the exact Lebesgue lengths of half-open dyadic cells within [0,1).
    depth = rng.randrange(1,7); N=2**depth
    cells = [(d,j) for d in range(depth+1) for j in range(2**d) if rng.random() < .3]
    values = {i: Q(rng.randrange(1,50),rng.randrange(1,20)) for i in cells}
    def path(k): return [i for i in cells if k//(2**(depth-i[0])) == i[1]]
    paths = [path(k) for k in range(N)]
    mass = sum(Q(1,2**i[0])*values[i] for i in cells)
    pts = [sum(values[i] for i in path) for path in paths]
    check('path_integral_exact', mass==sum(pts)/N)
    check('path_cap', mass<=max(pts))
    # p=3/4: choosing fourth-power factors makes every test rational.
    a,b,c = [{i: Q(rng.randrange(0,6),6) for i in cells} for _ in range(3)]
    # Normalize by the number of levels; each path has at most depth+1 entries.
    for arr in (a,b,c):
        for i in cells: arr[i] /= depth+1
    powered = {i: (a[i]*b[i]*c[i])**3 for i in cells}
    for path in paths:
        for arr in (a,b,c):
            assert sum(arr[i]**8 for i in path)<=1
        assert sum(powered[i] for i in path)<=3
    check('three_side_spatial_p_3_4', sum(Q(1,2**i[0])*powered[i] for i in cells)<=3)
    # Original cell minimum before fractional splitting; actual signed total.
    eta = Q(rng.randrange(1,20),20)**4
    err = {i: Q(rng.randrange(10),20) for i in cells}
    configs = {i: [Q(rng.randrange(10),20) for _ in range(rng.randrange(0,7))] for i in cells}
    total = {i: abs(sum(rng.choice([-1,1])*x**4 for x in configs[i])+err[i]) for i in cells}
    K = max(sum(sum(x**3 for x in configs[i]) for i in path) for path in paths)
    E = sum(Q(1,2**i[0])*err[i] for i in cells)
    lhs = sum(Q(1,2**i[0])*min(eta,total[i]) for i in cells)
    # eta^(1/4) is exact because eta is a rational fourth power.
    # recover the rational numerator /20 by search, not floating point.
    root = next(Q(n,20) for n in range(1,20) if Q(n,20)**4==eta)
    check('core_cell_minimum_p_3_4', lhs<=root*K+E)
print(json.dumps({'status':'PASS','checks':dict(checks),'total':sum(checks.values()),'kernel_verified':False},indent=2))
