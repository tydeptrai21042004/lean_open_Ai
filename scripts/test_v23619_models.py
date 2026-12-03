#!/usr/bin/env python3
"""Exact rational regressions for phase restoration, lift separation and cube algebra.
These finite tests neither compile Lean nor certify any manuscript result.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter, defaultdict
from random import Random
import json
rng=Random(23619); checks=Counter()
def vec(d): return [Q(rng.randint(-15,15),rng.randint(1,5)) for _ in range(d)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def scale(c,a): return [c*x for x in a]
def matvec(A,u): return [sum(x*y for x,y in zip(row,u)) for row in A]
def bil(A,u,v): return sum(x*y for x,y in zip(u,matvec(A,v)))
def trans(A): return list(map(list,zip(*A)))
def parts(A):
    T=trans(A); d=len(A)
    return ([[ (A[i][j]+T[i][j])/2 for j in range(d)] for i in range(d)],
            [[ (A[i][j]-T[i][j])/2 for j in range(d)] for i in range(d)])
for d in range(1,5):
    for _ in range(120):
        # rank-one fast orthogonal projector, genuinely non-diagonal in general.
        v=[Q(rng.randint(-3,3)) for _ in range(d)]
        if not any(v): v[0]=Q(1)
        vv=sum(x*x for x in v)
        Pf=[[v[i]*v[j]/vv for j in range(d)] for i in range(d)]
        Ps=[[Q(i==j)-Pf[i][j] for j in range(d)] for i in range(d)]
        u=vec(d); n=[Q(rng.randint(-12,12)) for _ in range(d)]; C=[vec(d) for _ in range(d)]; Cs,Ca=parts(C)
        uf,us,nf,ns=matvec(Pf,u),matvec(Ps,u),matvec(Pf,n),matvec(Ps,n)
        assert bil(Ca,uf,nf)==0
        w=sub(u,n)
        lhs=bil(C,u,w)
        rhs=bil(Cs,u,u)/2+bil(Ca,uf,us)-bil(Ca,uf,ns)+bil(Cs,w,w)/2+bil(Ca,us,w)-bil(Cs,n,n)/2
        assert lhs==rhs; checks['actual_matrix_phase']+=1
        # clear denominators, use even residue period
        from math import lcm
        P=lcm(*(x.denominator for row in Cs for x in row))
        a=[rng.randrange(2*P) for _ in range(d)]; m=[rng.randint(-4,4) for _ in range(d)]
        k=[x+2*P*y for x,y in zip(a,m)]
        assert (bil(Cs,k,k)/2-bil(Cs,a,a)/2).denominator==1
        checks['even_residue_phase']+=1
# Exact finite support regrouping in the group algebra Q[Q/Z].
# This tests phase equality modulo 1, not approximate floating point exp.
for d in (1,2,3):
    for _ in range(80):
        from math import lcm
        C=[[Q(rng.randint(-3,3),rng.randint(1,4)) for _ in range(d)] for _ in range(d)]
        Cs,Ca=parts(C); P=lcm(*(x.denominator for row in Cs for x in row)); P0=2*P
        u=vec(d); base=Q(rng.randint(-7,7),5)
        # fast projection onto first coordinate, slow retains all others
        uf=[u[0]]+[Q(0)]*(d-1); us=sub(u,uf)
        before=defaultdict(Q); after=defaultdict(Q); families=defaultdict(list)
        # support in coordinate radius 1 around the unbounded u
        import math
        for n in product(*(range(math.ceil(x-1),math.floor(x+1)+1) for x in u)):
            w=sub(u,n); amp=Q(rng.randint(-4,4),3)
            before[(base+bil(C,u,w))%1]+=amp
            b=(0,)+n[1:]; a=tuple(x%P0 for x in n); m=tuple(x//P0 for x in n)
            families[(b,a)].append((m,amp)); assert tuple(x+P0*y for x,y in zip(a,m))==n
        for (b,a),terms in families.items():
            outer=base+bil(Cs,u,u)/2+bil(Ca,uf,us)-bil(Ca,uf,b)-bil(Cs,a,a)/2
            for m,amp in terms:
                n=[x+P0*y for x,y in zip(a,m)]; w=sub(u,n)
                after[(outer+bil(Cs,w,w)/2+bil(Ca,us,w))%1]+=amp
        assert {k:v for k,v in before.items() if v}=={k:v for k,v in after.items() if v}
        checks['global_residue_restoration']+=1
        assert len(families)<=P0**d*(2*(max(map(abs,us))+d)+1)**d
        checks['actual_family_count']+=1
for d in range(1,5):
    for _ in range(150):
        i,a,b=rng.sample(range(4),3); x,t=vec(2); C=[vec(d) for _ in range(d)]; th,w,v,ki,kb=(vec(d) for _ in range(5))
        lhs=bil(C,scale(x+i*t,th),add(add(w,scale(i-a,v)),ki))+Q(i-b,b-a)*bil(C,scale(x+a*t,th),w)+Q(a-i,b-a)*bil(C,scale(x+b*t,th),add(add(w,scale(b-a,v)),kb))
        rhs=(i-a)*(i-b)*bil(C,scale(t,th),v)+bil(C,scale(x+i*t,th),ki)+Q(a-i,b-a)*bil(C,scale(x+b*t,th),kb)
        assert lhs==rhs; checks['matrix_progression_phase']+=1
        mj,ma,mt=([rng.randint(-12,12) for _ in range(d)] for _ in range(3))
        dj=sub(scale(x+i*t,th),mj); da=sub(scale(x+a*t,th),ma); dt=sub(scale(t,th),mt)
        k=[a0-j0+(i-a)*t0 for a0,j0,t0 in zip(ma,mj,mt)]
        assert sub(sub(dj,da),scale(i-a,dt))==k
        assert max(map(abs,k))<=max(map(abs,dj))+max(map(abs,da))+abs(i-a)*max(map(abs,dt))
        checks['integer_lift_catalog']+=1
        p,q=vec(2); assert p*x+q*t==((b*p-q)/(b-a))*(x+a*t)+((q-a*p)/(b-a))*(x+b*t)
        checks['linear_phase_separation']+=1
        f,g,h=(vec(rng.randint(1,6)) for _ in range(3))
        assert sum(f)*sum(g)*sum(h)==sum(x*y*z for x in f for y in g for z in h)
        checks['three_lattice_sums']+=1
for _ in range(500):
    s,t=rng.randint(1,8),rng.randint(1,8); b=[[abs(x) for x in vec(t)] for _ in range(s)]
    keys=[[rng.randrange(5) for _ in range(t)] for _ in range(s)]
    pooled=[sum(b[i][j] for i in range(s) for j in range(t) if keys[i][j]==k) for k in range(5)]
    assert sum(pooled)==sum(map(sum,b))<=s*max(map(sum,b)); checks['pooled_collision_envelope']+=1
    f=[Q(rng.randint(-10,10),10) for _ in range(8)]; g=[Q(rng.randint(-10,10),10) for _ in range(8)]
    from math import prod
    assert abs(prod(f)-prod(g))<=sum(abs(x-y) for x,y in zip(f,g)); checks['bounded_cube_perturbation']+=1
for N in range(1,10):
    G=list(product(range(N),repeat=4))
    low={ (x,(x+a)%N,(x+b)%N,(x+c)%N) for x,a,b,c in G }
    high={ ((x+a+b+c)%N,(x+b+c)%N,(x+a+c)%N,(x+a+b)%N) for x,a,b,c in G }
    assert low==set(G)==high; checks['finite_cube_automorphisms']+=2
print(json.dumps({'total':sum(checks.values()),'checks':dict(checks),'kernel_verified':False},indent=2))
