"""Exact return probabilities for simple random walk."""
from fractions import Fraction as F
from math import comb


def returns(d, n):
    # Split off the last coordinate of a multinomial square.
    c = [1] + [0] * n
    for _ in range(d):
        c = [sum(comb(k, j)**2 * c[k-j] for j in range(k+1))
             for k in range(n+1)]
    return [F(comb(2*k, k)*c[k], (2*d)**(2*k)) for k in range(n+1)]


def bubble(r):
    return sum((2*k-1)*v for k, v in enumerate(r) if k)
