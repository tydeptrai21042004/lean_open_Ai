#!/usr/bin/env python3
"""Exact rational finite models. Not a substitute for a Lean kernel check."""
from itertools import product
from fractions import Fraction as F
import random,json
rng=random.Random(23836)
counts={}
def check(kind,p):
    assert p,kind
    counts[kind]=counts.get(kind,0)+1

def signs(n): return list(product((-1,1),repeat=n))
def avg(xs):
    xs=list(xs); return sum(xs,F(0))/len(xs)
def norm2(v): return sum(x*x for x in v)
def vecsum(xs,ss,d): return tuple(sum(s*x[k] for x,s in zip(xs,ss)) for k in range(d))
for n in range(6):
    ss=signs(n)
    for i in range(n):
        flipped=[tuple(-x if j==i else x for j,x in enumerate(s)) for s in ss]
        check('flip_permutation',set(flipped)==set(ss))
    for i,j in product(range(n),repeat=2):
        check('second_covariance',avg(s[i]*s[j] for s in ss)==int(i==j))
    for i,j,k,l in product(range(n),repeat=4):
        val=avg(s[i]*s[j]*s[k]*s[l] for s in ss)
        exact=int(k==l) if i==j else int(j==l) if i==k else int(j==k) if i==l else 0
        check('fourth_covariance',val==exact)
        check('pairing_majorant',val<=int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k))
for trial in range(100):
    n=rng.randrange(0,7); d=rng.randrange(1,5)
    xs=[tuple(F(rng.randrange(-8,9),rng.randrange(1,7)) for _ in range(d)) for _ in range(n)]
    en=sum(map(norm2,xs)); ns=[norm2(vecsum(xs,s,d)) for s in signs(n)]
    check('Hilbert_second',avg(ns)==en)
    check('Hilbert_fourth',avg(v*v for v in ns)<=3*en*en)
for trial in range(50):
    I,J,P=[rng.randrange(1,4) for _ in range(3)]
    a,b=rng.randrange(I),rng.randrange(J)
    z={(i,j,p,q):F(rng.randrange(-8,9),rng.randrange(1,6)) for i,j,p,q in product(range(I),range(J),range(P),range(P))}
    val=avg(sum(e[a]*e[i]*h[b]*h[j]*s[p]*s[q]*v for (i,j,p,q),v in z.items())
            for e,h,s in product(signs(I),signs(J),signs(P)))
    check('matched_selector',val==sum(z[a,b,p,p] for p in range(P)))
    x=[[tuple(F(rng.randrange(-5,6),rng.randrange(1,5)) for _ in range(2)) for p in range(P)] for i in range(I)]
    vals=[]
    for e,s in product(signs(I),signs(P)):
        v=tuple(sum(e[i]*s[p]*x[i][p][k] for i in range(I) for p in range(P)) for k in range(2))
        vals.append(norm2(v))
    check('double_second',avg(vals)==sum(norm2(v) for row in x for v in row))
for trial in range(100):
    G,P,I=[rng.randrange(0,5) for _ in range(3)]
    energies=[[sum(F(rng.randrange(0,10),rng.randrange(1,10))**2 for _ in range(I)) for _ in range(P)] for _ in range(G)]
    local=[max(row,default=F(0)) for row in energies]
    check('aggregate_band_energy',sum(map(sum,energies))<=P*sum(local))
print(json.dumps({'counts':counts,'total':sum(counts.values()),'status':'PASS','kernel_verified':False},indent=2))
