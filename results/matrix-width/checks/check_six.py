"""Check the six-dimensional exception over Q.

Reconstruct the matrices on the original basis and check the conclusion
directly. No matrix package or reliance on a Jordan decomposition routine.
"""
from fractions import Fraction as Q

def require(test):
    if not test:
        raise ValueError("failed exact identity")

def diagonal(*d):
    return [[Q(x) if i == j else Q(0) for j in range(6)] for i, x in enumerate(d)]

def product(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def add(a, b, c=1):
    return [[x+c*y for x,y in zip(row,col)] for row,col in zip(a,b)]

unit = diagonal(*([1]*6))
target = diagonal(1,-5,1,1,1,1)
x = diagonal(Q(5,3),Q(-5,3),1,-1,1,-1)
x[0][1], x[1][0] = Q(1), Q(-16,9)
# f = second coordinate vector, e = (-1,-4/3,0,...), g = fourth.
# First and second coordinate vectors are -e-4f/3 and f.
m = diagonal(0,0,2,0,-2,0)
m[3][0], m[3][1] = Q(-8,3), Q(2)
m[0][3], m[1][3] = Q(-2), Q(-8,3)
r = add(target,x,-1)
y,z = ([[v/2 for v in row] for row in add(r,m,s)] for s in (1,-1))
for a in (x,y,z):
    require(all(isinstance(v,Q) for row in a for v in row))
    require(product(a,a) == unit)
    require(sum(a[i][i] for i in range(6)) == 0)
require(add(add(x,y),z) == target)
print("6: three traceless involutions, exact sum OK")
