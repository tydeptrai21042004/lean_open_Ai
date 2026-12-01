#!/usr/bin/env python3
"""Exact arithmetic regression of the new identities; not Lean verification."""
from fractions import Fraction as F
from itertools import permutations
from random import Random
from math import floor, factorial
rng = Random(215)

def det(a):
    n = len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)) *
               prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def prod(xs):
    r = 1
    for x in xs: r *= x
    return r

def bil(c,x,y):
    return sum(x[i]*c[i][j]*y[j] for i in range(len(x)) for j in range(len(y)))
def add(x,y): return [a+b for a,b in zip(x,y)]
def sub(x,y): return [a-b for a,b in zip(x,y)]
def vec(d): return [F(rng.randint(-15,15),rng.randint(1,9)) for _ in range(d)]
counts = dict(projector=0, phase=0, residue=0, floor=0, right_difference=0)
for _ in range(400):
    d = rng.randint(1,5); r = rng.randint(1,d)
    S = [[rng.randint(-5,5) for _ in range(d)] for _ in range(r)]
    G = [[sum(a*b for a,b in zip(x,y)) for y in S] for x in S]; D=det(G)
    if not D: continue
    H=max(1,max(abs(v) for row in S for v in row)); bound=factorial(r)*(1+d*H*H+H)**r
    assert 1<=abs(D)<=bound
    for j in range(d):
        nums=[det([[S[i][j] if a==k else G[i][a] for a in range(r)] for i in range(r)]) for k in range(r)]
        c=[F(n,D) for n in nums]
        assert all(sum(G[i][k]*c[k] for k in range(r))==S[i][j] for i in range(r))
        P=[sum(S[k][i]*c[k] for k in range(r)) for i in range(d)]
        assert all((D*v).denominator==1 and abs(D*v)<=H*r*bound for v in P)
        assert all(sum(S[k][i]*((i==j)-P[i]) for i in range(d))==0 for k in range(r))
    v=vec(d); b=[sum(S[i][j]*v[j] for j in range(d)) for i in range(r)]; T=max(abs(x) for x in b)
    c=[det([[b[i] if a==k else G[i][a] for a in range(r)] for i in range(r)])/D for k in range(r)]
    assert all(sum(G[i][j]*c[j] for j in range(r))==b[i] for i in range(r))
    assert all(abs(sum(S[k][i]*c[k] for k in range(r)))<=r*r*H*bound*T for i in range(d))
    counts['projector']+=1
for _ in range(500):
    d=4; C=[vec(d) for _ in range(d)]
    # Fast subspace dimension one is automatically isotropic.
    uf=[vec(1)[0],0,0,0]; nf=[vec(1)[0],0,0,0]; us=[0]+vec(3); ns=[0]+vec(3)
    u=add(uf,us); n=add(nf,ns); w=sub(u,n)
    sym=lambda x,y:(bil(C,x,y)+bil(C,y,x))/2
    skew=lambda x,y:(bil(C,x,y)-bil(C,y,x))/2
    assert bil(C,u,w)==sym(u,u)/2+skew(uf,us)-skew(uf,ns)+sym(w,w)/2+skew(us,w)-sym(n,n)/2
    counts['phase']+=1
    P=rng.randint(1,15); K=[[rng.randint(-9,9) for _ in range(d)] for _ in range(d)]; C=[[F(v,P) for v in row] for row in K]
    n=[rng.randint(-15,15) for _ in range(d)]; m=[rng.randint(-15,15) for _ in range(d)]; n2=add(n,[2*P*x for x in m])
    z=sum(m[i]*K[i][j]*n[j]+n[i]*K[i][j]*m[j]+2*P*m[i]*K[i][j]*m[j] for i in range(d) for j in range(d))
    assert (bil(C,n2,n2)-bil(C,n,n))/2==z
    counts['residue']+=1
    theta=vec(d); n=vec(d); lam,beta,v=vec(3); m=floor(v); h=v-m; w=sub([v*t for t in theta],n)
    assert lam*v*v+beta*v+bil(C,[v*t for t in theta],w)-(2*lam+bil(C,theta,theta))*v*h-h*bil(C,theta,w)+(lam+bil(C,theta,theta))*h*h-beta*h == lam*m*m+beta*m+bil(C,[m*t for t in theta],sub([m*t for t in theta],n))
    assert all(k==m for k in range(m-4,m+5) if 0<v-k<1)
    counts['floor']+=1
    theta=vec(d); z0=vec(d); a,b,c,e=vec(4); n0=rng.randint(-7,7)
    def g(n): return (add(z0,[n*t for t in theta]),a*n**3+b*n*n+c*n+e)
    def mul(x,y): return (add(x[0],y[0]),x[1]+y[1]+bil(C,x[0],y[0]))
    def inv(x): return ([-t for t in x[0]],-x[1]+bil(C,x[0],x[0]))
    def diff(f): return lambda n:mul(f(n+1),inv(f(n)))
    assert diff(diff(diff(g)))(n0)==([0]*d,6*a)
    counts['right_difference']+=1
print(counts)
print(sum(counts.values()),'exact-arithmetic regressions passed; Lean kernel verification not performed.')
