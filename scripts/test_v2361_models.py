#!/usr/bin/env python3
"""Exact regressions for lattice reindexing and phase identities.
The trigonometric polynomial checks use exact Gaussian integer coefficients,
with the common factor 2*pi in derivatives suppressed symbolically.
These are not tests of the Lean compiler or the general analytic proof.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import ceil, floor
rng=Random(2361)
counts={"periodization":0,"local_support":0,"slow_selector":0,"phase_separation":0,"fourier_polynomial":0}
for _ in range(400):
    dim=rng.randint(0,3); P=rng.randint(1,5)
    a=[rng.randrange(P) for _ in range(dim)]; shift=[rng.randint(-9,9) for _ in range(dim)]
    u=[F(rng.randint(-50,50),4) for _ in range(dim)]
    u2=[x+P*m for x,m in zip(u,shift)]; R=F(7,3)
    def lifts(v):
        box=[range(ceil((x-ai-R)/P),floor((x-ai+R)/P)+1) for x,ai in zip(v,a)]
        return sorted(tuple(x-ai-P*n for x,ai,n in zip(v,a,l)) for l in product(*box))
    assert lifts(u)==lifts(u2); counts['periodization']+=1
    u0=[x+F(rng.randint(-4,4),4) for x in u]
    support=product(*(range(ceil(x-R),floor(x+R)+1) for x in u))
    for n in support:
        assert all(abs(x-j)<=R+1 for x,j in zip(u0,n))
    counts['local_support']+=1
    q=rng.randint(1,12); aa=[rng.randint(-12,12) for _ in range(dim)]
    bb=aa.copy()
    if dim and rng.randrange(2): bb[rng.randrange(dim)]+=1
    w=[F(rng.randint(-20,20),5) for _ in range(dim)]
    s=[x+F(i,q) for x,i in zip(w,aa)]; N=[F(i,q) for i in bb]
    residue=[x-y-z for x,y,z in zip(s,w,N)]
    assert (all(abs(v)<F(1,3*q) for v in residue))==(aa==bb)
    counts['slow_selector']+=1
# Every arrangement of three distinct progression slots, both arbitrary and ordinary phases.
for i,a,b in product(range(4),repeat=3):
    if len({i,a,b})!=3: continue
    aa=F(i-b,b-a); ab=F(a-i,b-a)
    for _ in range(50):
        x,t,U,w,d,ka,kb,ki,lam,beta,p,q=[F(rng.randint(-20,20),rng.randint(1,9)) for _ in range(12)]
        yi,ya,yb=x+i*t,x+a*t,x+b*t
        lhs=U*yi*(w+(i-a)*d+ki)+aa*U*ya*(w+ka)+ab*U*yb*(w+(b-a)*d+kb)
        rhs=(i-a)*(i-b)*U*t*d+U*yi*ki+aa*U*ya*ka+ab*U*yb*kb
        assert lhs==rhs
        assert p*x+q*t==F(b*p-q,b-a)*ya+F(q-a*p,b-a)*yb
        assert lam*yi**2+beta*yi==-aa*lam*ya**2-ab*lam*yb**2+lam*(i-a)*(i-b)*t**2+beta*F(b-i,b-a)*ya+beta*F(i-a,b-a)*yb
        counts['phase_separation']+=3
# Exact coefficient rule for finite trigonometric polynomials, after factoring
# out (2*pi)^m. Complex integer pairs represent the Gaussian integers.
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
for _ in range(400):
    a={j:(rng.randint(-9,9),rng.randint(-9,9)) for j in range(-4,5)}
    m=rng.randrange(9); k=rng.choice(list(a)); derived=a.copy()
    for n in range(m): derived={j:mul((0,j),c) for j,c in derived.items()}
    z=(1,0)
    for _ in range(m):z=mul(z,(0,k))
    assert derived[k]==mul(z,a[k]);counts['fourier_polynomial']+=1
print('V236.1–3 models:',counts,'total',sum(counts.values()),'checks passed')
