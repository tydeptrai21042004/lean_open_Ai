#!/usr/bin/env python3
"""Finite arithmetic regressions only; no Lean or analytic certification."""
from fractions import Fraction as F
from random import Random
from collections import Counter
rng = Random(23830)
counts = Counter()
def check(name, condition):
    assert condition, name
    counts[name] += 1
for _ in range(500):
    root = F(rng.randrange(1, 200), rng.randrange(1, 20))
    a = F(rng.randrange(0, 100), 17)
    level = [root]
    total_len = total_cost = F(0)
    for n in range(rng.randrange(1, 8)):
        total_len += sum(level)
        total_cost += sum(x*a*F(rng.randrange(0,11),10) for x in level)
        children = []
        for x in level:
            m = rng.randrange(0,4)
            if m:
                weights = [rng.randrange(1,10) for _ in range(m)]
                children.extend(x*F(w,4*sum(weights)) for w in weights)
        check('generation_contraction', sum(children) <= sum(level)/4)
        check('generation_geometric', sum(level) <= root/F(4)**n)
        level = children
    check('length_packing', total_len <= F(4,3)*root)
    check('cost_packing', total_cost <= F(4,3)*a*root)
for _ in range(500):
    D, CN, R = (F(rng.randrange(0,100),10) for _ in range(3))
    k = rng.randrange(1,30)
    w = [F(1,2)**(k+j) for j in range(rng.randrange(1,15))]
    budget = sum((j+12)*wj for j,wj in enumerate(w))
    initial = F(rng.randrange(0,10))
    cost = sum(sum(D*wj*(1+CN)*R*F(rng.randrange(0,11),10) for _ in range(j+12)) for j,wj in enumerate(w))
    check('triangular_budget', cost <= D*budget*(1+CN)*R)
    check('absorption_budget', initial*R+cost <= (initial+D*budget+D*budget*CN)*R)
    check('restart_prefactor', F(4,3)*F(3,4)*D*R == D*R)
print(dict(counts))
print(f'{sum(counts.values())} exact checks passed')
