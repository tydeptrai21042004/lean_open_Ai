#!/usr/bin/env python3
"""Exact arithmetic checks of V202 reserves and finite restriction; not kernel tests."""
from fractions import Fraction as Q
from math import ceil
from itertools import product
import json, random
rng = random.Random(202)
counts = {}
def tick(k): counts[k] = counts.get(k, 0) + 1
def dyadic(s): return Q(2)**s
for _ in range(1000):
    d = rng.randrange(50); D = (d+1)**2
    B = Q(rng.randrange(1,100),rng.randrange(1,20))+1
    nu = Q(rng.randrange(1,100),rng.randrange(1,20))+1
    mu = Q(1,rng.randrange(1,100))
    Rf = dyadic(rng.randrange(-50,50)); R = Rf*dyadic(rng.randrange(0,20))
    Ri = Rf/dyadic(rng.randrange(0,20)); h = nu*Ri/Q(rng.randrange(1,20))
    H = rng.randrange(1,100*D+1)
    N = ceil(32*B); K = ceil(16*nu*Ri/h)
    assert 32*B <= N <= 33*B and N >= 0
    assert 16*nu*Ri <= h*K <= 17*nu*Ri and K >= 0
    A = 13200*D*B; E = 6800*D*nu*Rf; W = 2*nu*R
    assert 4*H*N <= A and h*4*H*K <= E
    tick('doubled_box_widths')
    Qmax = 2000000*D*B; Sigma = 2000000*D*nu
    assert max(6*A,54*A+144*B,2*(36*A+36*(2*B))+6*A) <= Qmax
    assert 2*(W+6*E)+E <= Sigma*R and E<=Sigma*Rf
    tick('shared_reserves')
    Gamma = 1000000*D*nu/mu
    Rs = Gamma*Rf*dyadic(rng.randrange(0,20))
    assert Gamma>0 and 30*nu<=mu*Gamma and 9*E <= mu*Rs/10
    tick('scalar_gap')
for _ in range(500):
    k = rng.randrange(0,25); t = rng.randrange(-80,80); s = t+k+1+rng.randrange(0,15)
    middle = set(rng.sample(range(t+1,s),k))
    assert len(middle)+1<=s-t and dyadic(k)*dyadic(t)<=dyadic(s)
    tick('middle_scale_gap')
for _ in range(500):
    rho = Q(rng.randrange(1,100),rng.randrange(1,100)); K = Q(rng.randrange(1,100))+1
    L = Q(rng.randrange(1,50))+1; M = Q(rng.randrange(1,50)); c = Q(1,8)
    r=16*K*L/rho
    assert r**7*(L/(c*rho))*M**2 == 8*16**7*K**7*(L/rho)**8*M**2
    # If the lower anchor bound is met, twice the cover count is paid by r.
    assert 2*K*M == r*(rho*M/(8*L))
    tick('growth_and_slab_budget')
for _ in range(500):
    # Choose rational tenth roots for an exact comparison, without floating point.
    delta_root = Q(1,rng.randrange(1,20)); delta=delta_root**10
    ell,L,K,C = [Q(rng.randrange(1,100)) for _ in range(4)]
    assert C*delta*ell*K**7*L**9 <= (C*ell*K*L*delta_root)**10
    tick('corrected_tenth_root')
for _ in range(500):
    scales=list(range(6)); roles=range(4)
    current=set(rng.sample(scales,3)); core=set(rng.sample(list(roles),3))
    labels=[set(rng.sample(range(5),rng.randrange(0,6))) for _ in roles]
    future=[set(rng.sample(range(5),rng.randrange(0,6))) for _ in roles]
    tuples={s:set(tuple(rng.randrange(5) for _ in roles) for _ in range(20)) for s in scales}
    covered={s:{a for a in tuples[s] if all(a[i] in labels[i] for i in core)} for s in scales}
    key=lambda a:all(a[i] in future[i] for i in core)
    restricted={s:{a for a in tuples[s] if s in current and all(a[i] in labels[i] for i in core) and key(a)} for s in scales}
    assert all(restricted[s]=={a for a in covered[s] if key(a)} for s in current)
    assert sum(map(len,restricted.values())) == sum(sum(key(a) for a in covered[s]) for s in current)
    tick('actual_key_restriction')
print(json.dumps({'checks':counts,'total':sum(counts.values()),'kernel_verified':False},indent=2))
