#!/usr/bin/env python3
"""Exact finite regressions for V236.16–18 and V237 partial.
The checks model polynomial identities and lattice estimates, not analytic proofs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, ceil, floor
from random import Random
import json
rng = Random(23618)
checks = Counter()
def q(): return Q(rng.randrange(-12,13),rng.randrange(1,9))
def vec(d): return [q() for _ in range(d)]
def dot(x,y): return sum((a*b for a,b in zip(x,y)),Q(0))
def mv(A,x): return [dot(a,x) for a in A]
def bil(A,x,y): return dot(x,mv(A,y))
def add(x,y,t=1): return [a+t*b for a,b in zip(x,y)]
def poly_mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def linpow(b,v,n): return [Q(comb(n,k))*b**(n-k)*v**k for k in range(n+1)]
# A general multivariate polynomial, not just a separable monomial.
# Compare the actual affine polynomial coefficient to an ordered-partial expansion.
for d in range(1,5):
    for _ in range(120):
        b,v=vec(d),vec(d); k=rng.randrange(5)
        terms=[(q(),tuple(rng.randrange(4) for _ in range(d))) for _ in range(5)]
        total=Q(0); tensor=Q(0); maxjet=Q(0)
        for c,powers in terms:
            a=[c]
            for i,p in enumerate(powers): a=poly_mul(a,linpow(b[i],v[i],p))
            total+=a[k]*factorial(k) if k<len(a) else 0
        for ix in product(range(d),repeat=k):
            counts=[ix.count(i) for i in range(d)]
            partial=Q(0)
            for c,powers in terms:
                if any(j>p for j,p in zip(counts,powers)): continue
                for i,(j,p) in enumerate(zip(counts,powers)): c*=Q(factorial(p),factorial(p-j))*b[i]**(p-j)
                partial+=c
            maxjet=max(maxjet,abs(partial)); weight=Q(1)
            for i in ix: weight*=v[i]
            tensor+=partial*weight
        assert total==tensor; checks['actual_polynomial_affine_jet']+=1
        assert abs(tensor)<=maxjet*(d*max(map(abs,v)))**k; checks['mixed_diagonal_bound']+=1
# Gevrey finite-horizon and explicit phase rates.
for d in range(1,5):
    for _ in range(150):
        H=Q(rng.randrange(1,8)); N=rng.randrange(1,12); k=rng.randrange(N+1); g=rng.randrange(1,5)
        assert (H*(k+1))**(g*(k+1)) <= ((H*(N+1))**g)**(k+1)
        checks['gevrey_horizon']+=1
        s,w,S,W=(vec(d) for i in range(4)); Cs=[vec(d) for i in range(d)]; Ca=[vec(d) for i in range(d)]; Ps=[vec(d) for i in range(d)]
        M=max([Q(1)]+[abs(z) for v in [s,w,S,W,*Cs,*Ca,*Ps] for z in v]); t=q()
        a=bil(Cs,W,W)/2+bil(Ca,S,W)
        b=(bil(Cs,W,w)+bil(Cs,w,W))/2+bil(Ca,S,w)+bil(Ca,s,W)
        c=bil(Cs,w,w)/2+bil(Ca,s,w)
        assert bil(Cs,add(w,W,t),add(w,W,t))/2+bil(Ca,add(s,S,t),add(w,W,t))==a*t*t+b*t+c
        checks['quadratic_chart_phase']+=1
        assert abs(b)<=3*d*d*M**3 and 2*abs(a)<=3*d*d*M**3
        checks['quadratic_phase_rates']+=1
        assert max(map(abs,add(S,mv(Ps,W),-1)))<=M+d*M*M
        checks['selector_velocity']+=1
# Exact rational lattice regrouping with unrestricted horizontal centers.
for d in range(4):
    for _ in range(120):
        P=rng.randrange(1,6); den=rng.randrange(1,8); R=Q(rng.randrange(0,8),2)
        K=[[rng.randrange(-5,6) for j in range(d)] for i in range(d)]
        u=[q()+rng.randrange(-10000,10001) for i in range(d)]
        Ps=[[Q(z,den) for z in row] for row in K]; s=mv(Ps,u)
        B=max([Q(0)]+[abs(z) for row in Ps for z in row]); S=max([Q(0)]+list(map(abs,s)))
        L=list(product(*(range(ceil(x-R),floor(x+R)+1) for x in u)))
        groups={}; orig=Q(0)
        for n in L:
            b=tuple(mv(K,n)); a=tuple(z%P for z in n); m=tuple((z-r)//P for z,r in zip(n,a)); w=add(u,n,-1)
            assert tuple(r+P*z for r,z in zip(a,m))==n
            assert all(abs(z)<=den*(S+d*B*R) for z in b)
            assert add(s,mv(Ps,w),-1)==[Q(z,den) for z in b]
            f=1+sum(w); orig+=f; groups.setdefault((b,a),{})[m]=f
        assert orig==sum(sum(g.values()) for g in groups.values())
        checks['exact_residue_assembly']+=1
        # Reconstruct each occupied group independently using the residue box.
        for (b,a),g in groups.items():
            ms=product(*(range(ceil((x-r-R)/P),floor((x-r+R)/P)+1) for x,r in zip(u,a)))
            expected={m:1+sum(add(u,tuple(r+P*z for r,z in zip(a,m)),-1)) for m in ms if tuple(mv(K,tuple(r+P*z for r,z in zip(a,m))))==b}
            assert expected==g
        checks['residue_box_reindex']+=1
# Restored frequency common denominator and linear-in-index bound.
for d in range(4):
    for _ in range(300):
        H=rng.randrange(1,12); T=rng.randrange(1,150)
        A,B,P0,P1=[rng.randrange(1,H+1) for i in range(4)]; n=rng.randrange(-H,H+1); ell=rng.randrange(-T,T+1)
        b=[rng.randrange(-H,H+1) for i in range(d)]; p=[rng.randrange(-T,T+1) for i in range(d)]
        num=n*B*P1*P0+dot(b,p)*A*P0+ell*A*B*P1
        assert Q(num,A*B*P1*P0)==Q(n,A)+Q(dot(b,p),B*P1)+Q(ell,P0)
        assert abs(num)<=(d+2)*H**4*T
        checks['frequency_denominator_and_height']+=1
# Full pure-phase exponent identity, including distinct original slots.
for _ in range(1000):
    i,j,a,b=rng.sample(range(-6,7),4); x,t,l,m,beta,gamma=(q() for i in range(6))
    ia=Q(b-i,b-a); ib=Q(i-a,b-a); ja=Q(b-j,b-a); jb=Q(j-a,b-a)
    assert l*(x+i*t)**2+beta*(x+i*t)+m*(x+j*t)**2+gamma*(x+j*t)==(ia*l+ja*m)*(x+a*t)**2+(ia*beta+ja*gamma)*(x+a*t)+(ib*l+jb*m)*(x+b*t)**2+(ib*beta+jb*gamma)*(x+b*t)+(l*(i-a)*(i-b)+m*(j-a)*(j-b))*t*t
    checks['two_pure_phase_separation']+=1
print(json.dumps({'checks':dict(checks),'total':sum(checks.values()),'kernel_verified':False},indent=2))
