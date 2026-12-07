#!/usr/bin/env python3
"""Exact rational checks of phase, floor cells and endpoint mass.
Not a Lean build or proof of smooth chart complexity."""
from fractions import Fraction as Q
from collections import Counter
from random import Random
import json
rng = Random(23822)
counts = Counter()
def check(k, ok):
    assert ok, k
    counts[k] += 1

def rnd():
    return Q(rng.randrange(-20, 21), rng.randrange(1, 10))

def pair(C, x, y):
    return sum(xi * c * yj for xi, row in zip(x, C) for c, yj in zip(row, y))

for d in range(5):
    for _ in range(400):
        theta = [rnd() for i in range(d)]
        n = [rng.randrange(-20, 21) for i in range(d)]
        C = [[rnd() for j in range(d)] for i in range(d)]
        lam, beta, v = rnd(), rnd(), rnd()
        m = v // 1
        h = v - m
        w = [v*t-ni for t, ni in zip(theta,n)]
        sample = [m*t-ni for t, ni in zip(theta,n)]
        check('amplitude_shift', [wi-h*t for wi,t in zip(w,theta)] == sample)
        K = pair(C, theta, theta)
        lift = lam*v*v+beta*v+pair(C,[v*t for t in theta],w)-(2*lam+K)*v*h-h*pair(C,theta,w)+(lam+K)*h*h-beta*h
        target = lam*m*m+beta*m+pair(C,[m*t for t in theta],sample)
        check('bilinear_lift_phase', lift == target)
        check('open_floor_selector', [i for i in range(m-3,m+4) if 0<v-i<1] == ([] if h==0 else [m]))

# Piecewise-linear cutoff model; it tests endpoint mass, not Gevrey regularity.
# η rises linearly from 0 to 1 in ε, remains 1, then falls linearly.
for L in range(1, 65):
    for k in (*range(2, 25), 64, 128, 512):
        eps = Q(1,k)
        loss = Q(0)
        raw = Q(0)
        smooth = Q(0)
        cell_sum = Q(0)
        for j in range(L):
            a,b = Q(j,L),Q(j+1,L)
            for frac in (Q(1,100),Q(1,3),Q(1,2),Q(99,100)):
                x=a+(b-a)*frac
                check('mesh_floor', (L*x)//1==j)
            # Two independently chosen values on the two cell halves.
            f0, f1 = (Q(rng.randrange(-8,9),8) for _ in range(2))
            sample = Q(rng.randrange(-8,9),8)
            mid = (a+b)/2
            raw += (mid-a)*f0*sample + (b-mid)*f1*sample
            cell_mean = (f0+f1)/2
            cell_sum += cell_mean*sample/L
            # Each endpoint triangle has area ε/(2L).
            left_defect = eps/(2*L)
            right_defect = eps/(2*L)
            defect = left_defect + right_defect
            check('cell_cutoff_mass', defect <= 2*eps/L)
            loss += defect
            smooth += (mid-a-left_defect)*f0*sample + (b-mid-right_defect)*f1*sample
        check('total_cutoff_mass', loss == eps and loss <= 2*eps)
        check('cutoff_correlation_error', abs(raw-smooth)<=2*eps)
        check('exact_mesh_correlation', raw==cell_sum and abs(raw)<=1)
        kappa=abs(raw)
        if eps<=kappa/8:
            check('quantitative_transfer', abs(smooth)>=3*kappa/4)
print(json.dumps({'checks':sum(counts.values()),'categories':dict(counts),'kernel_verified':False},indent=2))
