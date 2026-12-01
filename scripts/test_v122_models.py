#!/usr/bin/env python3
"""Independent finite/exact-arithmetic tests, not a Lean build or proof."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import json
rng = Random(122)
counts = dict(packing=0, word_normalization=0, iterative_removal=0,
              nonfuture=0, petridis=0, small_growth=0, anchor_packing=0,
              annular=0, pure_gap=0, final_algebra=0)

def plus(A,B): return {a+b for a in A for b in B}
def subsets(A):
    a=sorted(A)
    for n in range(len(a)+1):
        for x in combinations(a,n): yield set(x)

# Construct finite residual sets and color witnesses with a common neighborhood.
for _ in range(400):
    U=set(range(-rng.randrange(1,5),rng.randrange(1,5))) | {0}
    Q={c:rng.randrange(-30,31) for c in range(rng.randrange(1,20))}
    S={rng.randrange(-35,36) for _ in range(50)}
    W={x:{c for c,q in Q.items() if x-q in U} for x in S}
    S={x for x in S if W[x]}; P=[]
    for x in sorted(S):
        if all(x-y not in {a-b for a in U for b in U} for y in P): P.append(x)
    assert all(any(x-y in {a-b for a in U for b in U} for y in P) for x in S)
    assert all(not (W[x]&W[y]) for x,y in combinations(P,2))
    if S: assert len(P)*min(map(lambda x:len(W[x]), S))<=len(Q)
    counts['packing']+=1
for _ in range(600):
    i,l=rng.sample(range(4),2); A=i-l; C=rng.choice([-3,-2,-1,1,2,3]); m=6//A
    B=rng.randrange(1,12); n=[rng.randrange(-4*B,4*B+1) for _ in range(3)]
    z=[F(rng.randrange(-20,21),rng.randrange(1,10)) for _ in n]
    q=F(rng.randrange(-100,101),7); e=F(rng.randrange(-100,101),11); W=abs(e)
    shift=lambda n:sum((a*b for a,b in zip(n,z)),F(0))
    x=(e-C*q-36*shift(n))/A; np=[-m*a for a in n]
    assert x+C*q/A==6*shift(np)+e/A
    assert max(map(abs,np))<=24*B and abs(e/A)<=W
    counts['word_normalization']+=1
for _ in range(400):
    S=set(range(rng.randrange(80))); R=S.copy(); k=rng.randrange(1,12); chunks=[]
    while len(R)>=k:
        B=set(rng.sample(sorted(R),rng.randrange(k,len(R)+1))); chunks.append(B); R-=B
    assert len(R)<k and len(chunks)*k+len(R)<=len(S)
    assert set.union(R,*chunks)==S
    counts['iterative_removal']+=1
    J=rng.randrange(1,15); covers=[{x for x in S if rng.random()<.3} for _ in range(J)]
    nonfuture=[b-set().union(*covers[i+1:]) for i,b in enumerate(covers)]
    assert all(not (a&b) for a,b in combinations(nonfuture,2))
    assert sum(map(len,nonfuture))<=len(S)
    for i,b in enumerate(covers):
        for x in b-nonfuture[i]: assert any(x in c for c in covers[i+1:])
    counts['nonfuture']+=1
for _ in range(400):
    Z=set(rng.sample(range(-12,13),rng.randrange(1,8))); B=set(rng.sample(range(-9,10),rng.randrange(0,7)))
    X=min((Y for Y in subsets(Z) if Y),key=lambda Y:F(len(plus(Y,B)),len(Y)))
    r=F(len(plus(X,B)),len(X)); C=set(rng.sample(range(-8,9),rng.randrange(0,8))); c=rng.randrange(-9,10)
    assert len(plus(plus(X,B),C|{c}))-len(plus(plus(X,B),C)) <= r*(len(plus(X,C|{c}))-len(plus(X,C)))
    assert len(plus(plus(X,B),C))<=r*len(plus(X,C))
    Bm={0}
    for m in range(5):
        assert len(plus(X,Bm))<=r**m*len(X)
        Bm=plus(B,Bm)
    counts['petridis']+=1
for _ in range(300):
    N=rng.randrange(1,12); a=[F(rng.randrange(1,10))]
    for i in range(N): a.append(a[-1]*F(rng.randrange(1,9),3))
    if a[-1]>2**N*a[0]: a[-1]=2**N*a[0]
    assert any(a[i+1]<=2*a[i] for i in range(N))
    counts['small_growth']+=1
for _ in range(300):
    P=set(rng.sample(range(30),rng.randrange(0,12))); A={100*x for x in rng.sample(range(20),rng.randrange(0,10))}
    assert len(plus(A,P))==len(A)*len(P)
    counts['anchor_packing']+=1
for _ in range(500):
    mu=F(rng.randrange(1,11),10); nu=F(rng.randrange(1,9)); R=F(rng.randrange(1,100),7)
    a=mu*R+(nu-mu)*R*F(rng.randrange(101),100)
    b,c,e=[mu*R*F(rng.randrange(-10,11),300) for _ in range(3)]
    assert abs(b)+abs(c)+abs(e)<=mu*R/10
    res=a-b+c-e; assert 9*mu*R/10<=abs(res)<=2*nu*R
    counts['annular']+=1
    err=mu*R*F(rng.randrange(-10,11),100); shift=res-err
    assert mu*R/1000<=abs(shift)<=1000*nu*R
    counts['pure_gap']+=1
for _ in range(400):
    rho,delta,ell,L,K,M,c=[F(rng.randrange(1,10),rng.randrange(1,10)) for _ in range(7)]
    q=c*rho/(delta*ell); G=c*rho*M*M/L
    C=q*G/(K**7*(L/rho)**8*M*M)
    assert rho**10==C/c**2*delta*ell*K**7*L**9
    counts['final_algebra']+=1
print(json.dumps({'checks':counts,'total':sum(counts.values()),'kernel_verified':False},indent=2))
