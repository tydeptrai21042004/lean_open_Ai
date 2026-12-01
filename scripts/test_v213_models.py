#!/usr/bin/env python3
"""Independent rational regression checks; not Lean elaboration or proof."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import floor, ceil
rng = Random(213)
checks = 0
# Verify denominator-cleared sampling, including zero-dimensional charts.
for d in range(4):
    for _ in range(30):
        P = rng.randint(1, 12)
        b = F(rng.randint(1, 5), rng.randint(1, 6))
        q = ceil(4/b) + 1
        M = q**d
        v = [F(rng.randint(-100000, 100000), rng.randint(1, 20)) for i in range(d)]
        seen = {}
        for j in range(M+1):
            x = [b*j*u/(M*P) for u in v]
            n = tuple(floor(u) for u in x)
            k = tuple(floor(q*(u-a)) for u,a in zip(x,n))
            if k in seen:
                i, old = seen[k]
                t = b*(j-i)/M
                n = tuple(a-c for a,c in zip(n,old))
                w = [a-t*u/P for a,u in zip(n,v)]
                assert b/M <= t <= b and q <= 4/b+2
                assert all(abs(a)<=b/4 for a in w)
                assert all(abs(t*u-P*a)<=P*b/4 for u,a in zip(v,n))
                break
            seen[k] = (j,n)
        else:
            raise AssertionError('pigeonhole return missing')
        checks += 1
# Check denominator clearing for skew pairings.
for _ in range(600):
    d=rng.randrange(5); P=rng.randrange(1,25)
    K=[[rng.randrange(-10,11) for _ in range(d)] for _ in range(d)]
    n=[rng.randrange(-100,101) for _ in range(d)]
    m=[rng.randrange(-100,101) for _ in range(d)]
    s=sum(F(P*n[i])*F(K[i][j],P)*(P*m[j])-F(P*m[i])*F(K[i][j],P)*(P*n[j]) for i,j in product(range(d),repeat=2))
    z=P*sum(n[i]*K[i][j]*m[j]-m[i]*K[i][j]*n[j] for i,j in product(range(d),repeat=2))
    assert s==z
    checks+=1
# Actual vs auxiliary augmented extension: identical after restricting
# to a selected cell inside the birth set, regardless of outside values.
for _ in range(600):
    n=rng.randrange(1,12); x=rng.randrange(20)
    births=[set(rng.sample(range(20),rng.randrange(1,21))) for i in range(n)]
    cell=set(rng.sample(range(20),rng.randrange(1,21)))
    mask=[i for i in range(n) if cell<=births[i]]
    for i in range(n):
        a=rng.randrange(1,8); phi=rng.randrange(-10000,10001)
        priv=[a if j==i else 0 for j in range(n)]
        aux=[phi if x in births[i] else 0]+priv
        actual=([phi]+priv) if x in births[i] else [0]*(n+1)
        if x not in cell or i not in mask:
            aux=actual=[0]*(n+1)
        assert aux==actual
    checks+=1
# Test the explicit threshold used for all skew and return-pair errors.
for _ in range(600):
    K=F(rng.randrange(0,10000),rng.randrange(1,50))
    a0=F(rng.randrange(1,100),rng.randrange(1,50))
    a=min(a0,1/(4*(K+1)))
    assert 0<a<=a0 and a<=F(1,4) and K*a*a<=F(1,4)
    checks+=1
print(f'{checks} independent V212–V213 arithmetic/model checks passed (not kernel verification).')
