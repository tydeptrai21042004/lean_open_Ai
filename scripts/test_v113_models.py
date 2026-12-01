#!/usr/bin/env python3
"""Independent numerical checks of V113 inequalities; NOT Lean execution."""
import random, cmath, math
r=random.Random(113)
def z(): return complex(r.uniform(-20,20),r.uniform(-20,20))
def unit(): return cmath.exp(1j*r.uniform(-math.pi,math.pi))
counts=dict(cutoff=0, recurrence=0, overlap=0, radius=0, count=0)
for _ in range(2000):
    a,b,ap,bp,p=z(),z(),z(),z(),unit()
    A,B=abs(a),max(abs(b),abs(bp)); da,db,dp=abs(ap-a),abs(bp-b),abs(p-1)
    assert abs(ap*bp*p-a*b)<=da*B+A*db+A*B*dp+1e-9
    counts['cutoff']+=1
    X,Y,u,v=z(),z(),unit(),unit()
    assert abs(abs(u*X-v*Y)-abs(X-v/u*Y))<1e-10
    counts['recurrence']+=1
    x=[z() for _ in range(r.randrange(1,50))]; y=[z() for _ in x]
    assert abs(sum(x)-sum(y))<=len(x)*max(abs(a-b) for a,b in zip(x,y))+1e-9
    counts['overlap']+=1
    d=10**r.uniform(-10,0); D=10**r.uniform(0,10); rho=d/(100*D)
    assert rho>0 and 2*rho<1 and D*rho<=d/6
    counts['radius']+=1
    v=10**r.uniform(-5,2); energy=r.uniform(0,1000)
    # Exact rational arithmetic for sample-count test, avoiding floating point near integers.
    from fractions import Fraction as Q
    c=(Q(d)/3)**2*Q(v); E=Q(energy); M=E//c+1
    assert M>0 and E<M*c
    counts['count']+=1
print(counts, 'total:',sum(counts.values()))
