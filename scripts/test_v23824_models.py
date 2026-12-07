#!/usr/bin/env python3
"""Exact arithmetic checks for the coordinate construction; not Lean proofs."""
from fractions import Fraction as Q
import random, json, math
from collections import Counter
r = random.Random(23824)
counts = Counter()
def check(k, pred):
    assert pred, k
    counts[k] += 1
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def scale(n,x): return tuple(n*a for a in x)
def randomvec(d): return tuple(Q(r.randint(-100,100),r.randint(1,13)) for _ in range(d))
for p in range(5):
    for q in range(4):
        for _ in range(100):
            T = [[[r.randint(-7,7) for j in range(p)] for i in range(p)] for k in range(q)]
            def B(x,y): return tuple(sum((T[k][i][j]*x[i]*y[j] for i in range(p) for j in range(p)),Q(0)) for k in range(q))
            def mul(a,b): return (add(a[0],b[0]), add(add(a[1],b[1]),B(a[0],b[0])))
            def inv(a): return (neg(a[0]), add(neg(a[1]), B(a[0],a[0])))
            zero = ((0,)*p,(0,)*q)
            a,b,c = [(randomvec(p),randomvec(q)) for _ in range(3)]
            check('associativity',mul(mul(a,b),c)==mul(a,mul(b,c)))
            check('inverse',mul(a,inv(a))==zero and mul(inv(a),a)==zero)
            m=tuple(math.floor(x) for x in a[0]); u=sub(a[1],B(a[0],m)); n=tuple(math.floor(x) for x in u)
            v=mul(a,(neg(m),neg(n)))
            check('unit_box',all(0<=x<1 for x in v[0]+v[1]))
            check('coset',all(Q(x).denominator==1 for x in sum(mul(inv(a),v),())))
            z0,t=randomvec(p),randomvec(p); s0,s1,s2=(randomvec(q) for _ in range(3))
            def g(n): return (add(z0,scale(n,t)),add(add(s0,scale(n,s1)),scale(n*n,s2)))
            def D(h,g): return lambda n: mul(g(n+h),inv(g(n)))
            n,h,k,l=(r.randint(-100,100) for _ in range(4))
            check('first_difference',D(h,g)(n)[0]==scale(h,t))
            check('mixed_second',D(k,D(h,g))(n)==((0,)*p,sub(scale(2*h*k,s2),scale(h*k,B(t,t)))))
            check('mixed_third',D(l,D(k,D(h,g)))(n)==zero)
print(json.dumps({'checks':dict(counts),'total':sum(counts.values()),'kernel_verified':False},indent=2))
