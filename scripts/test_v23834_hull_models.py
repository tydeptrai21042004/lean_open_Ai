#!/usr/bin/env python3
"""Exact-rational diagnostics for dyadic truncation and actual hull cuts, not kernel tests."""
from fractions import Fraction as F
from random import Random
from collections import Counter
import json
rng=Random(2383401)
checks=Counter()
def check(k,h):
    assert h,k
    checks[k]+=1

def run(depth, groups, C, budget_multiplier=1):
    L=2**depth
    cells=[(d,i) for d in range(depth+1) for i in range(2**d)]
    def block(i):
        d,j=i; w=2**(depth-d); return range(j*w,(j+1)*w)
    def anc(j,i): return j[0]<=i[0] and i[1]//2**(i[0]-j[0])==j[1]
    hulls=[{i for i in cells if rng.random()<.5} for _ in range(groups)]
    fs=[[F(rng.randrange(0,33), rng.randrange(1,7)) for _ in range(L)] for _ in range(groups)]
    scores=[{i:sum(f[x] for x in block(i))/len(block(i)) for i in S} for S,f in zip(hulls,fs)]
    m=[[max((v for i,v in a.items() if x in block(i)),default=F(0)) for x in range(L)] for a in scores]
    support=sum(len(set(x for i in S for x in block(i))) for S in hulls)
    energy=sum(map(sum,fs))
    # Allow loose support and energy budgets, including empty group families.
    M=max(F(1),F(support,L))*budget_multiplier
    e=max(F(1,8),energy/L)*budget_multiplier
    b=e/M
    E=e*L
    T=C*e
    n=0
    while F(2)**n<C*M: n+=1
    check('base_support_budget',b*sum(v>0 for a in m for v in a)<=E)
    check('dyadic_horizon',T<=2**n*b and (n==0 or 2**(n-1)*b<T))
    def trunc(t): return sum(min(t,v) for a in m for v in a)
    check('base_truncation',trunc(b)<=E)
    for j in range(n+1):
        t=2**j*b
        tail=t*sum(v>t for a in m for v in a)
        check('aggregate_weak_L1',tail<=energy)
        check('single_layer',trunc(2*t)<=trunc(t)+tail)
        check('dyadic_integral_budget',trunc(t)<=(j+1)*E)
    check('logarithmic_horizon_integral',trunc(T)<=(n+1)*E)
    # Select U to ensure the small relative stopping cost 2/C.
    U=C*(n+1)*e
    def partial(a,i): return max((v for j,v in a.items() if anc(j,i)),default=F(0))
    bad={i for i in cells if any(partial(a,i)>T for a in scores) or sum(partial(a,i) for a in scores)>U}
    cuts={i for i in bad if not any(j!=i and anc(j,i) for j in bad)}
    stopped=set(x for i in cuts for x in block(i))
    I={x for x in range(L) if any(a[x]>T for a in m)}
    J={x for x in range(L) if sum(min(T,a[x]) for a in m)>U}
    check('first_cut_domination',stopped<=I|J)
    check('individual_loss',len(I)<=energy/T)
    check('joint_markov',len(J)<=trunc(T)/U)
    check('combined_cut_loss',len(stopped)<=energy/T+trunc(T)/U)
    check('small_relative_loss',len(stopped)<=2*F(L)/C)

for i in range(300):
    run(rng.randrange(0,7),rng.randrange(0,10),F(rng.randrange(1,65),rng.randrange(1,5))+1, rng.randrange(1,4))
# Sharp single-layer example, zero energy and very large support multiplier.
run(0,0,F(1)); run(4,0,F(128)); run(5,3,F(32),16)
for t,z in [(F(1),F(2)),(F(0),F(7)),(F(5),F(5)),(F(2),F(0))]:
    check('pointwise_edges',min(2*t,z)<=min(t,z)+(t if z>t else 0))
print(json.dumps(dict(cases=303,checks=dict(checks),total=sum(checks.values()),status='PASS',kernel_verified=False),indent=2))
