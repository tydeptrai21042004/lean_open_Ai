#!/usr/bin/env python3
"""Exact finite counterparts of V238.3–4; no claim of Lean certification."""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random
from math import prod
import json
R=Random(23834); checks=Counter(); W=list(product((0,1),repeat=3))
# Gaussian integers represented exactly by integer tuples.
def add(a,b): return a[0]+b[0],a[1]+b[1]
def conj(a): return a[0],-a[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sq(a): return a[0]**2+a[1]**2
def sm(xs):
    s=(0,0)
    for a in xs:s=add(s,a)
    return s
def pr(xs):
    s=(1,0)
    for a in xs:s=mul(s,a)
    return s
def val():return R.randrange(-3,4),R.randrange(-3,4)
# Exact diagonal energy with no real-part truncation.
for N in range(2,7):
    pts=list(product(range(N),repeat=4))
    for _ in range(15):
        f=[val() for _ in range(N)]
        def face(a,b,x):return pr((f[x],conj(f[(x+a)%N]),conj(f[(x+b)%N]),f[(x+a+b)%N]))
        raw=sm(pr((conj(f[(x+a*w[0]+b*w[1]+c*w[2])%N]) if sum(w)%2 else f[(x+a*w[0]+b*w[1]+c*w[2])%N]) for w in W) for x,a,b,c in pts)
        energy=sum(sq(sm(face(a,b,x) for x in range(N))) for a,b in product(range(N),repeat=2))
        assert raw==(energy,0)
        checks['complex_diagonal_energy']+=1
# Actual finite box reflections, all three coordinates and every reflected half.
# Uniform averaging cancels from both sides of each squared inequality.
for N in (2,3):
    pts=list(product(range(N),repeat=6))
    vertices=[[ (p[w[0]]+p[2+w[1]]+p[4+w[2]])%N for w in W ] for p in pts]
    def box(F):
        return sm(pr(conj(F[i][v]) if sum(W[i])%2 else F[i][v] for i,v in enumerate(row)) for row in vertices)
    def refl(F,j,b):return [F[W.index(tuple(b if k==j else w[k] for k in range(3)))] for w in W]
    for _ in range(12):
        F=[[val() for _ in range(N)] for w in W]
        A=box(F)
        for j in range(3):
            a,b=box(refl(F,j,0)),box(refl(F,j,1))
            assert a[1]==b[1]==0 and min(a[0],b[0])>=0
            assert sq(A)<=a[0]*b[0]
            checks['box_reflection']+=1
        diag=[box([F[i]]*8) for i in range(8)]
        assert all(v[1]==0 and v[0]>=0 for v in diag)
        assert sq(A)**4<=prod(v[0] for v in diag)
        checks['eighth_power_GCS']+=1
        for w in W:
            G=F
            for j,b in enumerate(w):G=refl(G,j,b)
            assert G==[F[W.index(w)]]*8
            checks['reflection_leaves']+=1
# Cauchy–Schwarz with complex integral sections.
for _ in range(400):
    n=R.randrange(1,10); a=[val() for _ in range(n)]; b=[val() for _ in range(n)]
    assert sq(sm(mul(x,conj(y)) for x,y in zip(a,b)))<=sum(map(sq,a))*sum(map(sq,b))
    checks['complex_CS']+=1
# Support no-wrap check on all integer representatives, including endpoints.
for L in range(1,17):
    for y in range(-3*L,4*L+1):
        k=(y//(16*L))
        z=y-16*L*k
        if 0<=z<L:assert k==0
        checks['discrete_no_wrap']+=1
# Exact rational transfer and cell averaging models.
for _ in range(600):
    C=Q(R.randrange(-40,41),11); Ca=Q(R.randrange(-40,41),13)
    D=Q(R.randrange(-40,41),17); Da=Q(R.randrange(-40,41),19)
    eps=max(abs(C-Ca),abs(D-Da))/8; eta=abs(Ca-Da)
    assert abs(C-D)<=16*eps+eta
    checks['transfer_error']+=1
    a=[Q(R.randrange(-40,41),13) for _ in range(R.randrange(1,9))]; z=Q(R.randrange(-40,41),17)
    assert abs(sum(a)/len(a)-z)<=max(abs(x-z) for x in a)
    checks['cell_average']+=1
print(json.dumps({'total':sum(checks.values()),'checks':dict(checks),'kernel_verified':False},indent=2))
