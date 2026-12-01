#!/usr/bin/env python3
"""Independent exact rational model checks; not a Lean kernel test."""
from fractions import Fraction as F
from random import Random
from collections import Counter
import json
rng=Random(149); counts=Counter()
def check(key,cond):
    assert cond,key
    counts[key]+=1
def rnd(h,x): return 6*h*(x//(6*h))
for _ in range(300):
    d=rng.randrange(0,7); B=F(rng.randint(1,6)); Q=F(1000*(d+1)**2)*B
    mu=F(1,5); nu=F(2); sig=F(1000*(d+1)**2)*nu
    r=F(1,2**rng.randrange(0,10)); K=1+12+6*d*Q+54+216*d*B
    labels=sorted(set(F(rng.randint(-1000,1000),rng.randint(1,30)) for _ in range(12)))
    e=min([abs(x-y) for x in labels for y in labels if x!=y]+[F(1)])
    h=min(e/24,min(sig*r/2,mu*r/1000)/K)
    check('common_step_budget',h>0 and 12*h<e and (12+6*d*Q)*h<=sig*r/2 and (54+216*d*B)*h<=mu*r/2 and 6*d*Q*h<=mu*r/1000)
    check('label_injectivity',len({rnd(h,x) for x in labels})==len(labels))
    z=[F(rng.randint(-1000,1000),17) for _ in range(d)]; zr=[rnd(h,v) for v in z]
    n=[rng.randint(-int(B),int(B)) for _ in range(d)]
    t=rng.sample(range(4),3); l=next(i for i in range(4) if i not in t)
    a=[F(rng.randint(-100,100),19) for _ in range(4)]
    residual=sum((i-l)*a[i] for i in t)+36*sum(x*y for x,y in zip(n,z))
    new=sum((i-l)*rnd(h,a[i]) for i in t)+36*sum(x*y for x,y in zip(n,zr))
    check('annular_error',abs(new-residual)<=(54+216*d*B)*h)
    # finite neighborhood representation of a real difference; u,v have
    # non-grid errors individually but their difference is a grid point.
    N=int(24*B); W=8*nu*r; width=-(-W//h)
    p=[rng.randint(-N,N) for _ in range(d)]; q=[rng.randint(-N,N) for _ in range(d)]
    k=rng.randint(-2*width,2*width)
    if abs(h*k)>2*W: k=0
    eps=F(h*k,2); u=6*sum(x*y for x,y in zip(p,zr))+eps; v=6*sum(x*y for x,y in zip(q,zr))-eps
    n2=[a-b for a,b in zip(p,q)]; x=u-v
    check('real_to_finite_cover',x==6*sum(a*b for a,b in zip(n2,zr))+h*k and all(abs(a)<=2*N for a in n2) and abs(k)<=2*width)
    # actual gap reduction: test a low or a high shift with perturbation.
    value=mu*r/2000 if rng.randrange(2)==0 else 2000*nu*r
    value+=rng.choice([-1,1])*mu*r/1000
    check('relaxed_pure_gap',not(mu*r/100<=abs(value)<=100*nu*r))
for _ in range(500):
    S=set(rng.randrange(-200,201) for _ in range(rng.randrange(1,100))); k=rng.randrange(0,20)
    P=[]
    for s in sorted(S,reverse=True):
        if all(abs(s-t)>k for t in P): P.append(s)
    check('scale_thinning',set(P)<=S and all(abs(s-t)>k for s in P for t in P if s!=t) and len(S)<=len(P)*(2*k+1))
    s,t=sorted(rng.sample(range(-40,41),2),reverse=True); kk=rng.randrange(s-t+1)
    R=F(rng.randint(1,100),7)
    check('dyadic_gap',2**kk*R*F(2)**t<=R*F(2)**s)
    C=set(rng.sample(range(t+1,s),rng.randrange(s-t)))
    check('middle_gap',len(C)+1<=s-t)
    mu=F(1,4); nu=F(2); Gamma=30*nu/mu
    radii=[R/Gamma*F(rng.randrange(0,101),100) for _ in range(3)]
    residuals=[rng.choice([-1,1])*nu*r*F(rng.randrange(0,101),100) for r in radii]
    check('small_residuals',sum(map(abs,residuals))<=mu*R/10)
print(json.dumps({'checks':dict(counts),'total':sum(counts.values()),'kernel_verified':False},indent=2))
