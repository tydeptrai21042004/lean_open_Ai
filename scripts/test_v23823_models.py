#!/usr/bin/env python3
"""Exact rational tests of p.25 sampled chart reduction; not Lean proofs."""
from fractions import Fraction as Q
from itertools import product
from math import floor, lcm
from random import Random
from collections import Counter
import json
rng=Random(23823)
counts=Counter()
def check(category, condition):
    assert condition, category
    counts[category]+=1

def dot(C,x,y):
    return sum((x[i]*C[i][j]*y[j] for i in range(len(x)) for j in range(len(x))), Q(0))

def frac(x): return x-floor(x)
def rand(): return Q(rng.randint(-80,80),rng.randint(1,13))
for d in range(5):
    for case in range(100):
        C=[[rand() for j in range(d)] for i in range(d)]
        P=lcm(1, *(c.denominator for row in C for c in row))
        K=[[int(P*c) for c in row] for row in C]
        theta=[rand()+rng.randint(-10**5,10**5)*P for i in range(d)]
        q=[floor(t/P) for t in theta]
        shift=[P*v for v in q]
        t0=[t-s for t,s in zip(theta,shift)]
        lam,beta=rand(),rand()
        lam0=lam+dot(C,shift,t0)
        lr,br=frac(lam0),frac(beta)
        check('coefficient_remainders',0<=lr<1 and 0<=br<1)
        check('horizontal_remainders',all(0<=t<P for t in t0))
        for k in (-23,-3,-1,0,1,7,31):
            x=[k*t for t in t0]
            for repeat in range(3):
                n=[floor(t)+rng.randint(-2,2) for t in x]
                oldn=[a+s*k for a,s in zip(n,shift)]
                oldx=[k*t for t in theta]
                w=[a-b for a,b in zip(x,n)]
                oldw=[a-b for a,b in zip(oldx,oldn)]
                check('amplitude_reindex',w==oldw)
                oldphase=lam*k*k+beta*k+dot(C,oldx,oldw)
                shifted=lam0*k*k+beta*k+dot(C,x,w)
                integer=k*sum(q[i]*K[i][j]*n[j] for i in range(d) for j in range(d))
                check('integer_phase_defect',oldphase==shifted-integer)
                reduced=lr*k*k+br*k+dot(C,x,w)
                check('phase_mod_one',frac(oldphase)==frac(reduced))
            # Exact actual support sets for a compact tent amplitude, including d=0.
            if d<=3 and case<20:
                def support(z): return set(product(*(range(floor(t)-1,floor(t)+3) for t in z)))
                def terms(z,la,be):
                    out=Counter()
                    for n in support(z):
                        w=[a-b for a,b in zip(z,n)]
                        weight=Q(1)
                        for u in w: weight*=max(Q(0),1-abs(u))
                        if weight: out[frac(la*k*k+be*k+dot(C,z,w))]+=weight
                    return out
                check('complete_supported_sum',terms([k*t for t in theta],lam,beta)==terms(x,lr,br))
        R=Q(rng.randint(0,8)); h=Q(rng.randint(-20,20),20)
        w=[Q(rng.randint(-20,20),20)*R+t*h for t in t0]
        check('lift_support',all(abs(z)<=R+P for z in w))
print(json.dumps({'checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
