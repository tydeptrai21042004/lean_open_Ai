#!/usr/bin/env python3
"""Exact arithmetic/finite regression tests for V227, not Lean certification."""
from itertools import product
from fractions import Fraction as Q


def run():
    checks = 0
    # Actual two-coordinate rational evaluations of height 2 and scale r_n=2^-n.
    for L in range(1, 65):
        values = (Q(1), Q(2)**(3*L))
        scales = {n for n in range(-L, 3*L+1)
                  if any(1 <= Q(2)**(-n)*v <= Q(2)**L for v in values)}
        assert len(scales) == 2*(L+1)
        checks += 1
    # PRE and CURRENT use the same shifts and cell. Include whole graph paths
    # and primary images, not just individual edges.
    slopes = (-3, -1, 2, 6)
    for shifts in [(-1, 0, 1), (-2, 0, 2), (0,)]:
        for A in range(5):
            for B in range(A, 9):
                def component(m, threshold):
                    seen = {m}
                    while True:
                        new = seen | {j for i in seen for j in range(len(slopes))
                                      if any(abs(slopes[i]-slopes[j]+s) <= threshold for s in shifts)}
                        if new == seen:
                            return seen
                        seen = new
                for m in range(len(slopes)):
                    pre, current = component(m, A), component(m, B)
                    assert pre <= current
                    assert {i % 2 for i in pre} <= {i % 2 for i in current}
                    checks += 1
    # Gaussian rational coordinates: squared complex norm without rounding.
    def sub(x, y): return tuple(a-b for a, b in zip(x, y))
    def norm2(x): return sum(a*a for a in x)
    z = [(Q(a), Q(b)) for a, b in product(range(-1, 2), repeat=2)]
    for u, v, p, q in product(z, repeat=4):
        for e in (Q(0), Q(1, 4), Q(1)):
            assert e*norm2(sub(sub(v, q), sub(u, p))) <= 2*e*(norm2(sub(v,u))+norm2(sub(q,p)))
            checks += 1
    # Exact factorization and unique assignments for 3 and 4 core roles.
    for m in (3, 4):
        for n in (0, 1, 2):
            for bits in product((False, True), repeat=m*n):
                good = [bits[t*m:(t+1)*m] for t in range(n)]
                expected = tuple(next((j for j in range(m) if not row[j]), None) for row in good)
                for final in product((False, True), repeat=m):
                    matches = []
                    for a in product(range(m), repeat=n):
                        joint = all(final) and all(a[t] == expected[t] for t in range(n))
                        masks = all(final[j] and all(good[t][j] for t in range(n) if j < a[t])
                                    and all(not good[t][j] for t in range(n) if j == a[t])
                                    for j in range(m))
                        assert joint == masks
                        if masks: matches.append(a)
                        checks += 1
                    assert len(matches) == int(all(final) and None not in expected)
                    checks += 1
    print(f'{checks} V227 exact-arithmetic/finite regression checks passed; no kernel certification.')


if __name__ == '__main__':
    run()
