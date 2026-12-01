#!/usr/bin/env python3
"""Independent finite mathematical checks. Not Lean elaboration or proof verification."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import Counter
import json

rng = Random(131)
checks = Counter()

def record(name, condition):
    assert condition, name
    checks[name] += 1

def round_grid(h, x):
    return 6*h*(x//(6*h))

for _ in range(400):
    h = F(rng.randint(1, 9), rng.randint(10, 100))
    x = F(rng.randint(-500,500), rng.randint(1,50))
    xp = round_grid(h,x)
    record('grid_rounding', abs(xp-x)<=6*h and all((xp/(a*h)).denominator==1 for a in (-3,-2,-1,1,2,3)))
    d = rng.randrange(7)
    z = [F(rng.randint(-100,100),19) for j in range(d)]
    n = [rng.randint(-8,8) for j in range(d)]
    record('uniform_shift_error', abs(sum(a*(round_grid(h,b)-b) for a,b in zip(n,z)))<=d*8*6*h)

# Strict separation and widened pure-gap checks with rational data.
for _ in range(400):
    R = F(rng.randrange(1,100),10); mu=F(1,2); nu=F(2); Sigma=F(40)
    x = Sigma*R+R; y=F(0); s=F(0)
    e=Sigma*R/8; E=Sigma*R/4
    xp=x+rng.choice((-1,1))*e; yp=y+rng.choice((-1,1))*e; sp=s+rng.choice((-1,1))*E
    record('separation_margin', abs(xp-yp+sp)>Sigma*R/2)
    z=rng.choice((mu*R,nu*R)); zp=z+rng.choice((-1,1))*mu*R/2
    record('annular_margin', mu*R/2<=zp<=2*nu*R)
    x=rng.choice((F(0),1001*nu*R,-1001*nu*R)); xp=x+rng.choice((-1,1))*mu*R/1000
    record('pure_gap_margin', not (mu*R/100<=abs(xp)<=100*nu*R))

# Exact residual occurrence restriction, pair multiplicity, and nonfuture mass.
for _ in range(250):
    m=rng.randrange(3,9); L=3
    tuples=[(i,j,(i+j)%m) for i in range(m) for j in range(m)]
    data={s:set() for s in range(8)}
    for a in tuples:
        for s in rng.sample(list(data),rng.randrange(1,L+1)):
            data[s].add(a)
    A=set(rng.sample(range(m),rng.randrange(m+1))); B=set(rng.sample(range(m),rng.randrange(m+1)))
    residual={s:{a for a in T if a[0] in A and a[1] in B} for s,T in data.items()}
    mass=sum(map(len,residual.values())); edges={(a[0],a[1]) for T in residual.values() for a in T}
    record('restricted_pair_mass', mass<=L*len(edges)<=L*len(A)*len(B))
    record('residual_adjacency_mass', sum((i,j) in edges for i in range(m) for j in range(m))==len(edges))
    ai=[set(rng.sample(range(m),rng.randrange(m+1))) for b in range(4)]
    aj=[set(rng.sample(range(m),rng.randrange(m+1))) for b in range(4)]
    ni=[A.difference(*ai[b+1:]) for b,A in enumerate(ai)]
    nj=[B.difference(*aj[b+1:]) for b,B in enumerate(aj)]
    masses=[sum(a[0] in ni[b] and a[1] in nj[b] for s in (2*b,2*b+1) for a in data[s]) for b in range(4)]
    cap=max(masses,default=0)
    record('nonfuture_core_pair_bound', sum(masses)**2<=L*cap*m*m)

# Prefix cuts retain every bin and form ordered ranges without splitting a bin.
def prefix_cut(xs,t):
    s=0; j=0
    while j<len(xs) and s+xs[j]<=t:
        s+=xs[j];j+=1
    return xs[:j],xs[j:]
for _ in range(500):
    xs=[rng.randint(0,25) for j in range(rng.randrange(25,70))]; total=sum(xs); delta=max(xs)
    t=F(total,4); rest=xs; ranges=[]
    for j in range(3):
        P,rest=prefix_cut(rest,t); ranges.append(P)
        record('prefix_undershoot', t-delta<=sum(P)<=t)
    ranges.append(rest)
    if total>=8*delta:
        record('four_range_partition', sum(ranges,[])==xs and min(map(sum,ranges))*8>=total)

# Integer box dilation, with colliding frequency evaluations and zero widths.
def U(w,lam,t):
    return {sum(x*y for x,y in zip(p,lam)) for p in product(*(range(-t*a,t*a+1) for a in w))}
for _ in range(250):
    d=rng.randrange(4); w=[rng.randrange(3) for j in range(d)]; lam=[F(rng.randrange(-6,7),rng.randrange(1,4)) for j in range(d)]
    t=rng.randrange(5); Ut=U(w,lam,t); U1=U(w,lam,1)
    C=U([1]*d,[a*b for a,b in zip(w,lam)],t)
    record('finite_neighborhood_cover', Ut<={c+u for c in C for u in U1} and len(C)<=(2*t+1)**d and len(Ut)<=(2*t+1)**d*len(U1))
    record('neighborhood_symmetry_addition', 0 in Ut and Ut=={-a for a in Ut} and {a+b for a in Ut for b in U1}<=U(w,lam,t+1))
    for a in w:
        x=rng.randint(-t*a,t*a); k=x//a if a else 0; r=x-a*k
        record('integer_interval_split', abs(k)<=t and abs(r)<=a and x==a*k+r)
for d in range(60):
    n=d+1; N=50*n*n
    record('quadratic_search_cutoff', (4*N+3)**n<=2**N)

# Actual anchor translates, maximal packing, and its budget.
for _ in range(250):
    A=set(rng.sample(range(-10,11),rng.randrange(1,6))); U0=set(range(-2,3)); W={a-b for a in U0 for b in U0}
    X={a+u for a in A for u in U0}; X=set(rng.sample(sorted(X),rng.randrange(1,len(X)+1)))
    Y=max((X & {a+u for u in U0} for a in A),key=len)
    record('anchor_piece', len(X)<=len(A)*len(Y) and {a-b for a in Y for b in Y}<=W)
    B=set(rng.sample(range(-10,11),rng.randrange(1,6))); m=rng.choice((2,3)); S={0}
    for j in range(m): S={a+b for a in S for b in B}
    P=set()
    for a in sorted(S):
        if all(a-b not in W for b in P): P.add(a)
    record('sumset_cover', S<={p+u for p in P for u in W})
    images=[{y-p for y in Y} for p in P]; total=len(set().union(*images))
    record('growth_packing', total==len(P)*len(Y)<=len({x-s for x in X for s in S}))

for _ in range(600):
    d=rng.randrange(7); roles=rng.sample(range(4),3); l=next(i for i in range(4) if i not in roles)
    z=[F(rng.randint(-20,20),3) for j in range(d)]
    n={i:[rng.randint(-8,8) for j in range(d)] for i in roles}; m=[rng.randint(-8,8) for j in range(d)]
    u={i:F(rng.randint(-20,20),7) for i in roles}
    shift=lambda a:sum(x*y for x,y in zip(a,z))
    x={i:6*shift(n[i])+u[i] for i in roles}
    combined=[6*sum((i-l)*n[i][j] for i in roles)+36*m[j] for j in range(d)]
    record('box_linear_identity', sum((i-l)*x[i] for i in roles)+36*shift(m)==shift(combined)+sum((i-l)*u[i] for i in roles))
    a,b,f,g=[{i:F(rng.randrange(-100,101),13) for i in roles} for _ in range(4)]
    v=[ [rng.randrange(-5,6) for j in range(d)] for _ in range(4)]
    res=lambda x,n:sum((i-l)*x[i] for i in roles)+36*shift(n)
    record('output_residual_identity',res({i:a[i]-b[i]+f[i]-g[i] for i in roles},[v[0][j]-v[1][j]+v[2][j]-v[3][j] for j in range(d)])==res(a,v[0])-res(b,v[1])+res(f,v[2])-res(g,v[3]))

# Exact polynomial substitution, taking δ^(1/10) as a rational parameter.
for _ in range(300):
    L=F(rng.randrange(1,6)); ell=F(rng.randrange(1,6)); a=F(1,rng.randrange(1,8)); k=a*a; delta10=F(1,rng.randrange(1,9))
    C0=F(3); C1=F(2); C2=F(5); J=C0*L/a; K=C1*(L/k)**6
    record('geometry_accounting',4*C2*ell*L*delta10*J**4*K**4==4*C2*C0**4*C1**4*ell*L**29/(a**4*k**24)*delta10)
print(json.dumps({'tests':dict(checks),'total':sum(checks.values()),'kernel_verified':False},indent=2))
