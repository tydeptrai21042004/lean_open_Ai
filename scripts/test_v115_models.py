#!/usr/bin/env python3
"""Exact rational algebra and numerical finite chart checks, NOT Lean execution."""
from fractions import Fraction as Q
import cmath, math, random, itertools
r=random.Random(115)
counts={'lattice_integrality':0,'phase_increment':0,'chart_sum_error':0,'support_bound':0,'uniform_threshold':0}
def e(t): return cmath.exp(2j*math.pi*float(t%1))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(a,h): return tuple(x*h for x in a)
def theta(z): return max(Q(0),1-abs(z))
def chi(w): return math.prod(max(Q(0),1-abs(x)) for x in w)
for _ in range(1000):
    d=r.randrange(1,4); P=r.randrange(1,12)
    C=[[Q(r.randint(-9,9),P) for j in range(d)] for i in range(d)]
    def bil(a,b): return sum(a[i]*C[i][j]*b[j] for i in range(d) for j in range(d))
    m=tuple(Q(P*r.randint(-10**7,10**7)) for i in range(d))
    res=tuple(Q(r.randint(-10,10),100) for i in range(d))
    h=Q(r.randint(1,10),100); z=Q(r.randint(-110,110),100)
    V=scale(plus(m,res),1/h); u=scale(V,z)
    B=Q(r.randint(-10**7,10**7),13); b=Q(r.randint(-10**7,10**7),17)
    def phase(t,n): return B*t*t+b*t+bil(scale(V,t),sub(scale(V,t),n))
    omega=2*B*z*h+bil(u,scale(V,h))-(bil(u,m)-bil(m,u))
    constant=B*h*h+b*h+bil(m,res)+bil(res,res)
    S=list(itertools.product(*(range(math.floor(x)-1,math.floor(x)+3) for x in u)))
    def term(t,n): return float(theta(t)*chi(sub(scale(V,t),n)))*e(phase(t,n))
    old=[]; new=[]; db=0.; dp=0.
    for n in S:
        w=sub(u,n)
        assert bil(m,n).denominator==1
        counts['lattice_integrality']+=1
        assert phase(z+h,plus(n,m))-phase(z,n)==omega+constant+bil(res,w)-bil(m,n)
        counts['phase_increment']+=1
        if chi(w) or chi(plus(w,res)):
            assert max(map(abs,w))<=1+max(map(abs,res))
            counts['support_bound']+=1
        old.append(term(z,n)); new.append(term(z+h,plus(n,m)))
        db=max(db,float(abs(chi(plus(w,res))-chi(w))))
        dp=max(dp,abs(e(bil(res,w))-1))
    # This S contains every old and shifted active index (support radius 1).
    bound=len(S)*(float(abs(theta(z+h)-theta(z)))+db+dp)
    assert abs(sum(new)-e(omega+constant)*sum(old))<=bound+1e-10
    counts['chart_sum_error']+=1
    # Uniform sample threshold and positive energy contradiction in exact arithmetic.
    delta=Q(r.randint(1,100),100); v=Q(r.randint(1,100),100); energy=Q(r.randint(0,10000),100)
    mass=(delta/3)**2*v; M=energy//mass+1; a=delta/(4*M)
    assert M>0 and a>0 and M*a==delta/4 and energy<M*mass
    counts['uniform_threshold']+=1
print(counts, 'total:',sum(counts.values()))
