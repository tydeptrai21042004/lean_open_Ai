#!/usr/bin/env python3
"""Exact integer regression checks of terminal regrouping (not Lean proof checks)."""
from math import prod
from random import Random
rng = Random(232)
checks = 0
for n in range(33):
    for trial in range(100):
        f = [rng.randrange(-8, 9) for _ in range(4)]
        updates = [(rng.randrange(4), rng.randrange(-7, 8)) for _ in range(n)]
        r = f.copy()
        pair_sum = 0
        for t, (j, a) in enumerate(updates):
            for i, b in updates[:t]:
                if i != j:
                    pair_sum += prod(b if k == i else a if k == j else r[k] for k in range(4))
            r[j] -= a
        old = prod(r) + sum(prod(a if k == j else r[k] for k in range(4)) for j, a in updates)
        terms = [prod(r)] + [prod(f[k]-r[k] if k == j else r[k] for k in range(4)) for j in range(4)]
        new = sum(terms)
        assert old == new
        assert prod(f) == new + pair_sum
        assert abs(new) <= 5*max(map(abs, terms))
        checks += 3
print(f'V232 terminal regrouping: {checks} exact integer checks passed')
