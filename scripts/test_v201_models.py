#!/usr/bin/env python3
"""Exact arithmetic/finite-set checks for V201 constructions; not Lean tests."""
from fractions import Fraction as Q
from itertools import permutations, product
import json, random
rng=random.Random(201)
counts={}
def tick(key): counts[key]=counts.get(key,0)+1
def dot(n,z): return sum((x*y for x,y in zip(n,z)), Q(0))
def vmax(n): return max(map(abs,n),default=0)
for _ in range(600):
    d=rng.randrange(0,5); z=[Q(rng.randrange(-200,201),rng.randrange(1,10)) for _ in range(d)]
    h=Q(1,rng.randrange(1,12)); N,K,t=[rng.randrange(1,8) for _ in range(3)]
    a,b=([rng.randint(-t*N,t*N) for _ in z] for _ in range(2))
    ka,kb=[rng.randint(-t*K,t*K) for _ in range(2)]
    x,y=6*dot(a,z)+h*ka,6*dot(b,z)+h*kb
    n=[i-j for i,j in zip(a,b)]; u=h*(ka-kb)
    assert x-y==6*dot(n,z)+u and vmax(n)<=2*t*N and abs(u)<=2*h*t*K
    tick('same_box_witness')
for _ in range(600):
    d=rng.randrange(0,5); z=[Q(rng.randrange(-100,101),rng.randrange(1,9)) for _ in range(d)]
    i,j,k,l=rng.sample(range(4),4); a,b,c=i-l,j-l,k-l
    A,B,E,W=map(Q,[rng.randrange(1,9) for _ in range(4)])
    n,m=[[rng.randint(-int(A),int(A)) for _ in z] for _ in range(2)]
    p=[rng.randint(-int(B),int(B)) for _ in z]
    u,v=[Q(rng.randint(-int(E),int(E))) for _ in range(2)]
    e=Q(rng.randint(-int(W),int(W))); P,Q0=[Q(rng.randrange(-100,101),6) for _ in range(2)]
    x,y=P+6*dot(n,z)+u,Q0+6*dot(m,z)+v
    third=(e-a*x-b*y-36*dot(p,z))/c
    q=[-(6//c)*(a*ni+b*mi+6*pi) for ni,mi,pi in zip(n,m,p)]
    err=(e-a*u-b*v)/c
    assert third==-(a*P+b*Q0)/c+dot(q,z)+err
    assert vmax(q)<=36*A+36*B and abs(err)<=W+6*E
    tick('actual_fiber_localization')
for _ in range(600):
    d=rng.randrange(0,6); z=[Q(rng.randrange(-200,201),rng.randrange(1,12)) for _ in range(d)]
    i,j,k,l=rng.sample(range(4),4); co=[i-l,j-l,k-l]
    A,B,E=[rng.randrange(1,12) for _ in range(3)]
    n=[[rng.randint(-A,A) for _ in z] for _ in range(3)]
    shifts=[[rng.randint(-B,B) for _ in z] for _ in range(4)]
    m=[a-b+c-e for a,b,c,e in zip(*shifts)]
    u=[Q(rng.randint(-E,E),rng.randrange(1,8)) for _ in range(3)]
    x=[6*dot(ni,z)+ui for ni,ui in zip(n,u)]
    p=[6*sum(c*ni[q] for c,ni in zip(co,n))+36*m[q] for q in range(d)]
    err=sum(c*ui for c,ui in zip(co,u))
    assert sum(c*xi for c,xi in zip(co,x))+36*dot(m,z)==dot(p,z)+err
    assert vmax(p)<=54*A+144*B and abs(err)<=9*E
    tick('translated_form_reserves')
# Actual slab: generate positive residuals using the nonzero role coefficient
# for the third coordinate, then add pairs. This checks membership, not
# the difficult uniform packing estimate.
for _ in range(300):
    d=rng.randrange(0,4); z=[Q(rng.randrange(-100,101),6) for _ in range(d)]
    i,j,k,l=rng.sample(range(4),4); a,b,c=i-l,j-l,k-l
    B=rng.randrange(1,6); R=rng.randrange(1,15); nu=rng.randrange(1,5)
    tuples=[]; shifts=[]
    for _ in range(2):
        n=[rng.randint(-B,B) for _ in z]; x,y=[Q(rng.randrange(-40,41),6) for _ in range(2)]
        e=Q(rng.randint(1,nu*R)); third=(e-a*x-b*y-36*dot(n,z))/c
        tuples.append((x,y,third)); shifts.append(n)
    Bs=[set(v) for v in zip(*tuples)]; output=tuple(x+y for x,y in zip(*tuples))
    assert all(v in {a+b for a in s for b in s} for v,s in zip(output,Bs))
    shift=[a+b for a,b in zip(*shifts)]; assert vmax(shift)<=2*B
    assert abs(a*output[0]+b*output[1]+c*output[2]+36*dot(shift,z))<=2*nu*R
    tick('actual_slab_membership')
# Finite counting analogue of the birth-column energy bound. Columns outside
# birth sets are completely zero; physical/private squares are kept together.
for _ in range(300):
    D=rng.randrange(2,8); m=rng.randrange(1,20); L=rng.randrange(1,40)
    births=[set(rng.sample(range(L),rng.randrange(0,min(D,L)+1))) for _ in range(m)]
    R=set(rng.sample(range(m),rng.randrange(m+1))); energy=0
    for x in R:
        for l in range(L):
            phys=rng.randrange(-D,D+1) if l in births[x] else 0
            priv=rng.randrange(D+1) if l in births[x] else 0
            if phys**2+priv**2>D**2: priv=0
            assert phys**2+priv**2<=D**2
            energy+=phys**2+priv**2
    assert energy<=D**3*len(R)
    tick('birth_supported_energy')
print(json.dumps({'checks':counts,'total':sum(counts.values()),'lean_verified':False},indent=2))
