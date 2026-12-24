#!/usr/bin/env python3
"""Exact rational check of the inequalities for gamma = 5/4, rho0/rho1 = 2^-40.

Units rho1 = c1 = 1, k = rho0/rho1.  k^(gamma-1) = 2^-10 exactly.
X^2 = 2(1-k^(gamma-1))/((gamma-1)(1-k^2)) is the squared speed of the incident shock, u1 = (1-k)X.
A velocity M(s, kappa s) behind a steady shock (upstream speed M, density 1) is a zero of
F(s) = [1 + M^2(1-(1+kappa^2)s^2)/8]^4 (s-(1+kappa^2)s^2) - (1-s).
"""
from fractions import Fraction as Q

k = Q(1, 2**40)
root = Q(1, 2**10)
assert root**4 == k                                   # k^(1/4) = 2^-10
X2 = 2*(1 - root)/(Q(1, 4)*(1 - k*k))
u2 = (1 - k)**2*X2
assert u2 > 7 and X2 > u2

def F(M2, kap2, s):
    g = 1 - (1 + kap2)*s*s
    return (1 + M2*g/8)**4*(s - (1 + kap2)*s*s) - (1 - s)

# F(1/4) is increasing in M^2 and decreasing in kappa^2 while 1-(1+kappa^2)/16 > 0 and
# 1/4-(1+kappa^2)/16 > 0, so M^2 = 7, kappa = 1 is the worst case for M^2 >= 7, 0 < kappa <= 1.
low = F(Q(7), Q(1), Q(1, 4))
assert low == Q(1, 8)*(1 + Q(49, 64))**4 - Q(3, 4) and low > 0
for kap2 in (Q(1, 100), Q(1, 2), Q(1)):
    for M2 in (Q(7), u2, X2, Q(50)):
        assert F(M2, kap2, Q(0)) < 0 and F(M2, kap2, 1/(1 + kap2)) < 0 and F(M2, kap2, Q(1, 4)) >= low
# A little beyond kappa = 1, at M = u1: the maximal turning angle exceeds pi/4.
kap2 = Q(101, 100)
assert F(u2, kap2, Q(1, 4)) > 0 and F(u2, kap2, 1/(1 + kap2)) < 0 and F(u2, kap2, Q(0)) < 0
# At P0 with t = tan(theta_w) >= 1 the turning has tangent t(1-k)/(t^2+k), in (0,1):
# t^2+k-t(1-k) = t(t-1)+k(1+t) > 0.  The squared relative speed is X^2(k^2+t^2) > 7.
for t in (Q(1), Q(3, 2), Q(10), Q(10**6)):
    assert 0 < t*(1 - k) < t*t + k and X2*(k*k + t*t) > 7
# Control: at kappa = 3 (71.6 degrees) the same test point fails.
assert F(u2, Q(9), Q(1, 4)) < 0
print("example verified: theta_d < pi/4 < theta_s; F(1/4) >=", low, "=", float(low))
