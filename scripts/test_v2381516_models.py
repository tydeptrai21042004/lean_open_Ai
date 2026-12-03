#!/usr/bin/env python3
"""Exact finite and elementary integration models. Not Lean kernel verification."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
rng = Random(2381516)
counts = Counter()
W = list(product(range(2), repeat=3))

def vertices(z):
    return [z[0] + sum(w[i] * z[i+1] for i in range(3)) for w in W]

def mul_all(xs):
    a = Q(1)
    for x in xs:
        a *= x
    return a

def raw(f, z):
    return mul_all(f(x) for x in vertices(z))

# Grid homomorphism including negative integer representatives and wraparound.
for L in range(1, 13):
    N = 16*L
    for _ in range(200):
        j, k = (rng.randrange(-5*N, 5*N) for _ in range(2))
        assert Q((j+k)%N,L) == (Q(j%N,L)+Q(k%N,L)) % 16
        counts['cyclic_grid_additivity'] += 1
        z = tuple(rng.randrange(N) for _ in range(4))
        assert [Q(v%N,L) for v in vertices(z)] == [v%16 for v in vertices(tuple(Q(x,L) for x in z))]
        counts['grid_cube_vertex_identity'] += 1

# Periodic triangular test function; exact integral on any mesh cell by splitting at corners.
def tent(x):
    x %= 16
    return Q(1) - min(x, 16-x)/4

def integral_tent(a,b):
    cuts = sorted({a,b,*(Q(k*8) for k in range(int(a//8),int(b//8)+2) if a < k*8 < b)})
    return sum((v-u)*(tent(u)+tent(v))/2 for u,v in zip(cuts,cuts[1:]))

for L in range(1, 65):
    N = 16*L
    means = [L*integral_tent(Q(j,L),Q(j+1,L)) for j in range(N)]
    samples = [tent(Q(j,L)) for j in range(N)]
    assert sum(means)/N == integral_tent(Q(0),Q(16))/16
    counts['haar_cell_partition'] += 1
    assert abs(sum(means)/N-sum(samples)/N) <= Q(1,4*L)
    counts['haar_quadrature'] += 1
    for j, (m,s) in enumerate(zip(means,samples)):
        assert abs(m-s) <= Q(1,4*L) and abs(m)<=1
        counts['cell_mean_oscillation'] += 1
    for _ in range(10):
        z = tuple(Q(rng.randrange(N),L) for _ in range(4))
        w = tuple(x+Q(rng.randrange(101),100*L) for x in z)
        assert all(abs(a-b)<=Q(4,L) for a,b in zip(vertices(z),vertices(w)))
        counts['vertex_displacement'] += 1
        assert abs(raw(tent,z)-raw(tent,w)) <= Q(8,L)
        counts['bounded_cube_sample_error'] += 1

# Exact finite marginal counts and cube L1 perturbation; use signed rational inputs.
for N in range(2,8):
    Z = list(product(range(N),repeat=4))
    for i in range(8):
        c = Counter(vertices(z)[i]%N for z in Z)
        assert all(c[j]==N**3 for j in range(N))
        counts['finite_vertex_marginal'] += 1
    for _ in range(12):
        f=[Q(rng.randrange(-4,5),4) for _ in range(N)]
        g=[Q(rng.randrange(-4,5),4) for _ in range(N)]
        A=sum(raw(lambda x:f[x%N],z) for z in Z)
        B=sum(raw(lambda x:g[x%N],z) for z in Z)
        assert abs(A-B)<=8*N**3*sum(abs(x-y) for x,y in zip(f,g))
        counts['finite_cube_L1_perturbation'] += 1

# Cell-average L1 contraction for real affine differences, including crossings of zero.
def int_abs_affine(a,b,u,v):
    knots=[u,v]
    if a and u < -b/a < v:
        knots.insert(1,-b/a)
    return sum((y-x)*(abs(a*x+b)+abs(a*y+b))/2 for x,y in zip(knots,knots[1:]))
for L in range(1,33):
    for _ in range(20):
        a,b=Q(rng.randrange(-8,9),8),Q(rng.randrange(-8,9),8)
        avg=[a*Q(2*j+1,2*L)+b for j in range(L)]
        assert sum(map(abs,avg))/L <= int_abs_affine(a,b,Q(0),Q(1))
        counts['cell_mean_L1_contraction']+=1

# Four replacement bounds and a robust finite analogue of the ratio transfer.
for _ in range(500):
    e=Q(rng.randrange(1,100),100)
    xs=[Q(0)]
    for i in range(4): xs.append(xs[-1]+e*Q(rng.randrange(-100,101),100))
    assert abs(xs[-1]-xs[0])<=4*e
    counts['four_replacements']+=1
    delta=Q(rng.randrange(1,10),20); a=delta**8+Q(rng.randrange(0,10),100); b=Q(rng.randrange(1,101),100)
    # Quantified margin sufficient for ratio >= delta^8/2.
    N=a-delta**8/4; D=b+Q(1,4)
    assert N/D >= delta**8/2
    counts['positive_ratio_transfer']+=1

print(json.dumps({'total':sum(counts.values()),'checks':dict(counts),'kernel_verified':False},indent=2))
