#!/usr/bin/env python3
"""Exact finite/rational sanity checks; not a Lean elaboration test."""
from itertools import product, combinations
from fractions import Fraction as Q
import random, json
r=random.Random(151)
checks={}
def record(name,n): checks[name]=n
for mask in product([False,True],repeat=4):
    pairs=[(i,j) for i,j in combinations(range(4),2) if not mask[i] and not mask[j]]
    triples=[i for i in range(4) if all(mask[j] for j in range(4) if j!=i)]
    assert bool(pairs) != bool(triples)
record('role_dichotomy',16)
for _ in range(500):
    J,K=4,3
    core=set(r.sample(range(4),r.choice([3,4])))
    cover={(b,i,k):set(r.sample(range(8),r.randint(0,4))) for b,i,k in product(range(J),range(4),range(K))}
    own=lambda b,i:set().union(*(cover[b,i,k] for k in range(K)))
    for b in range(J):
        a=[r.randrange(8) for i in range(4)]
        future={i:[(c,k) for c in range(b+1,J) for k in range(K) if a[i] in cover[c,i,k]] for i in core}
        good=[i for i in core if future[i]]
        if len(good)>=3:
            roles=good[:3]; l=next(i for i in range(4) if i not in roles)
            key=(b,l,*(future[i][0] for i in roles))
            assert all(c>b and a[i] in cover[c,i,k] for i,(c,k) in zip(roles,key[2:]))
        else: assert len(set(range(4))-set(good))>=2
        for i in core:
            if a[i] in own(b,i):
                assert (not future[i]) == (not any(a[i] in own(c,i) for c in range(b+1,J)))
    for i in core:
        nf=[own(b,i)-set().union(*(own(c,i) for c in range(b+1,J))) for b in range(J)]
        assert sum(map(len,nf))==len(set().union(*nf))
record('future_assignments',500)
for _ in range(500):
    E=[tuple(r.randrange(8) for _ in range(4)) for _ in range(40)]; E=set(E)
    core=r.sample(range(4),r.choice([3,4])); own={i:set(r.sample(range(8),4)) for i in core}
    miss={i:{a for a in E if a[i] not in own[i]} for i in core}
    assert len(set().union(*miss.values()))<=sum(map(len,miss.values()))
record('missing_role_union',500)
for _ in range(1200):
    d=r.randrange(1,7); zeta=[Q(r.randrange(-100,101),r.randrange(1,20)) for _ in range(d)]
    ns=[[r.randrange(-20,21) for _ in range(d)] for _ in range(3)]
    S=lambda n:sum(x*y for x,y in zip(n,zeta))
    a,b,c=r.sample([-3,-2,-1,1,2,3],3); t=6//c; assert t*c==6 and abs(t)<=6
    A,B,u,v,e=[Q(r.randrange(-40,41),r.randrange(1,10)) for _ in range(5)]
    x=A+6*S(ns[0])+u; y=B+6*S(ns[1])+v
    z=(e-a*x-b*y-36*S(ns[2]))/c
    q=[-t*(a*i+b*j+6*k) for i,j,k in zip(*ns)]
    err=(e-a*u-b*v)/c
    assert z==-(a*A+b*B)/c+S(q)+err
    assert abs(err)<=abs(e)+abs(a)*abs(u)+abs(b)*abs(v)
record('third_coordinate_exact_identity',1200)
for _ in range(500):
    d=4; zeta=[Q(r.randrange(-30,31),7) for _ in range(d)]; N=20; E=Q(5)
    n,m,k=[[r.randint(-N,N) for _ in range(d)] for _ in range(3)]
    u,v,w=[Q(r.randrange(-50,51),10) for _ in range(3)]
    S=lambda n:sum(x*y for x,y in zip(n,zeta))
    a=Q(r.randrange(-30,31)); b=a+S(n)-S(m)-S(k)+u-v-w
    j=[x-y-z for x,y,z in zip(n,m,k)]
    assert a-b+S(j)==w-u+v and max(map(abs,j))<=3*N and abs(w-u+v)<=3*E
record('anchor_collision_reserve',500)
print(json.dumps({'checks':checks,'total':sum(checks.values()),'kernel_verified':False},indent=2))
