#!/usr/bin/env python3
"""Exact-rational checks for the new mathematical subarguments, not kernel evidence."""
from fractions import Fraction as F
from random import Random
rng=Random(235)
checks=0

def v(n): return [F(rng.randint(-10,10),rng.randint(1,9)) for _ in range(n)]
def add(x,y): return [a+b for a,b in zip(x,y)]
def sub(x,y): return [a-b for a,b in zip(x,y)]
def smul(t,x): return [t*a for a in x]
def l1(x): return sum(map(abs,x))

# Fast subspace is isotropic, but C need not vanish there or be symmetric globally.
# Use l1 norm in the exact algebraic test; the Lean theorem allows any norm with the stated skew bound.
for d in range(1,9):
    for r in range(d+1):
        for _ in range(50):
            C=[v(d) for _ in range(d)]
            for i in range(r):
                for j in range(i): C[i][j]=C[j][i]
            def pair(x,y): return sum(x[i]*C[i][j]*y[j] for i in range(d) for j in range(d))
            def fast(x): return x[:r]+[F(0)]*(d-r)
            def slow(x): return [F(0)]*r+x[r:]
            z,e,m=v(d),v(d),fast(v(d)); q=v(1)[0]; t=F(rng.randint(1,10),10)
            fz,sz,fe,se=fast(z),slow(z),fast(e),slow(e)
            fh,sh=smul(t,fe),smul(t,se)
            def eff(q,fz,sz,fh,sh):
                return 2*q+(pair(add(fz,sz),add(fh,sh))+pair(add(fh,sh),add(fz,sz)))/2+(pair(fz,sh)-pair(sh,fz))/2+(pair(fh,sz)-pair(sz,fh))/2
            Q=eff(q,fz,sz,fe,se)
            E=eff(t*q,fz,sz,fh,sh)
            R=2*t*q+pair(add(fz,sz),add(fh,sh))-pair(add(fz,sz),m)+pair(m,add(fz,sz))
            residual=sub(m,fh)
            assert pair(fz,fh)==pair(fh,fz) and pair(fz,residual)==pair(residual,fz)
            assert E==t*Q
            assert R==E+(pair(sz,sh)-pair(sh,sz))/2-(pair(sz,residual)-pair(residual,sz))
            K=max(abs(C[i][j]-C[j][i]) for i in range(d) for j in range(d))
            bound=abs(R)+K*l1(sz)*(l1(sh)/2+l1(residual))
            assert abs(E)<=bound
            assert abs(Q)<=bound*10
            assert sub(m,fast(smul(t,e)))==smul(-1,fast(sub(smul(t,e),m)))
            assert l1(residual)<=l1(sub(smul(t,e),m))
            checks+=7
# Partition refinement: splitting masses cannot decrease the variation budget;
# reassembling identical word values gives the same finite integral.
for _ in range(1000):
    a,b,x=v(3)
    assert (a+b)*x==a*x+b*x
    assert abs(a+b)<=abs(a)+abs(b)
    checks+=2
# Zero-horizontal scaling at a/2, with exact rational quantities.
for _ in range(1000):
    a=F(rng.randint(1,100),rng.randint(1,100)); q=v(1)[0]
    R=abs(2*(a/2)*q)
    assert abs(q)==R/a
    checks+=1
print(f'V235 models: {checks} exact rational checks passed')
