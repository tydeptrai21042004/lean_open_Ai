#!/usr/bin/env python3
"""Independent exact arithmetic regressions, not Lean kernel checks."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
rng=Random(220)
counts={}
def record(name): counts[name]=counts.get(name,0)+1
for _ in range(500):
    n=rng.randrange(0,10)
    f=[F(rng.randrange(-5,6),rng.randrange(1,7)) for _ in range(4)]
    slot=[rng.randrange(4) for _ in range(n)]
    d=[F(rng.randrange(-5,6),rng.randrange(1,7)) for _ in range(n)]
    r=f[:]; pairs=F(0)
    for t in range(n):
        for u in range(t):
            if slot[u]!=slot[t]:
                v=r[:];v[slot[u]]=d[u];v[slot[t]]=d[t];pairs+=prod(v)
        r[slot[t]]-=d[t]
    remainder=prod(r)
    for u in range(n):
        v=r[:];v[slot[u]]=d[u];remainder+=prod(v)
    assert prod(f)==remainder+pairs
    # Independently enumerate the full product, grouping by earliest levels.
    choices=[[(None,r[i])]+[(u,d[u]) for u in range(n) if slot[u]==i] for i in range(4)]
    explicit=[F(0),F(0)]
    for terms in product(*choices):
        explicit[sum(u is not None for u,_ in terms)>=2]+=prod(v for _,v in terms)
    assert explicit==[remainder,pairs]
    record('chronological expansion and independent enumeration')
for _ in range(500):
    n=rng.randrange(0,50);k=rng.randrange(0,25)
    e=[F(0)]
    for i in range(n+k): e.append(e[-1]+F(rng.randrange(10),rng.randrange(1,8)))
    b=e[-1]
    total=sum(e[s+k]-e[s] for s in range(n))
    assert 0<=total<=k*b
    assert total==sum(sum(e[s+j+1]-e[s+j] for s in range(n)) for j in range(k))
    record('rolling energy and lag accounting')
for _ in range(500):
    p=rng.randrange(1,18);w=rng.randrange(0,p+1)
    z=[[F(rng.randrange(-8,9),rng.randrange(1,7)) for j in range(p+1)] for i in range(p+1)]
    terms=[(F(i-j,p),z[i][j],abs(i-j)<=w) for i in range(p+1) for j in range(p+1)]
    near=sum(a*b for a,b,keep in terms if keep);far=sum(a*b for a,b,keep in terms if not keep)
    assert near+far==sum(a*b for a,b,_ in terms)
    assert abs(near)<=F(w,p)*sum(abs(b) for _,b,keep in terms if keep)
    record('coupled near-band split and bound')
print(counts)
print(f'{sum(counts.values())} model cases passed; kernel verification not performed.')
