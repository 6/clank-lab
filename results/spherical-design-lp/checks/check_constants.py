"""Exact rational checks for the numerical inequalities in the paper.

All calculations use integers and Fraction. The radius, quadrature and
power-series estimates come from the hand derivation. The comments give
the reductions that let their numerical inequalities be checked at E=64.
"""
import argparse
from fractions import Fraction as F
from math import comb, factorial


E = 64


def require(condition, label):
    if not condition:
        raise SystemExit(f"FAIL {label}")


def exp_bounds(x, degree):
    # For x > 0 the first omitted term is positive. Every subsequent ratio
    # is at most x/(degree+2), so the omitted tail is bounded geometrically.
    ratio = x / (degree + 2)
    require(0 < x and ratio < 1, "exponential remainder domain")
    lower = sum(x**n / factorial(n) for n in range(degree + 1))
    first_omitted = x ** (degree + 1) / factorial(degree + 1)
    return lower, lower + first_omitted / (1 - ratio)


def log_bounds(x, terms):
    # log(x) = 2 sum_{j>=0} t^(2j+1)/(2j+1), t=(x-1)/(x+1).
    # Bound the positive tail using its first denominator and ratio t^2.
    t = (x - 1) / (x + 1)
    require(0 < t < 1 and terms >= 1, "logarithm remainder domain")
    lower = 2 * sum(t ** (2*j + 1) / (2*j + 1) for j in range(terms))
    remainder = 2 * t ** (2*terms + 1) / ((2*terms + 1) * (1 - t*t))
    return lower, lower + remainder


def a_upper(h):
    # Both positive 1/E corrections decrease with E for h >= 2.
    return 1 + F(2*h - 3, E) + F(h*h, 2*E*E)


def radius_and_a():
    # For j>=1, the two denominator differences proving b_j^2,L_j<=j/d
    # expand in j-1 with nonnegative coefficients (d>=4):
    # b: 4(j-1)^2 + (3d-4)(j-1);
    # L: 4(j-1)^2 + 3d(j-1) + d.
    # The fourth-power walk sum with b_j^2<=j/d is
    # (l-1)*l*(l-3/2)/d^2 <= l^3/d^2.
    # r_t <= E^-2 + 2/sqrt(E), a decreasing envelope; sqrt(64)=8.
    r_t = F(1, E*E) + F(2, 8)
    require(r_t * r_t < F(1, 15), "r_t^2 < 1/15 at E=64")

    # e>=8 gives 4e-2 >= (15/4)e. The upper bound y<=4/E
    # then gives y/(1+y) >= (7/2)e/d.
    require(4 - F(2, 8) == F(15, 4), "y lower coefficient")
    require(F(15, 4) / (1 + F(4, E)) >= F(7, 2), "y/(1+y) lower coefficient")
    # The V_2 lower bound uses 1/(1+2e/d)>=1-2e/d and (e-1)^2>=e^2-2e.
    # For 0<=a<=1, the derivative of a^2+((2h+2)a-5a^3)/E
    # is >= (2-15/E)a+(2h+2)/E.
    require(2 - F(15, E) > 0, "A upper bound increasing in a")
    small_a = F(8*7*7, E*E)
    require(small_a < F(1, 10) < 1, "A < 1/10 for e < 8, l < 4e")
    # h<=2E gives 1+(2h-3)/E+h^2/(2E^2) <= 1+4+2.
    require(1 + 4 + 2 == 7, "global middle-range A bound")
    print(f"PASS radii and A, r_t^2 <= {r_t*r_t}, small-e A <= {small_a}")


def short_range():
    # q<=E^-2+2 sqrt(1/E+17/E^2); both summands decrease with E.
    # Subtract E^-2 and square to avoid a square-root approximation.
    q = F(2, 7)
    gap = q - F(1, E*E)
    require(gap > 0 and 4*F(E + 17, E*E) < gap*gap, "short q < 2/7")
    second_moment_bound = F(2016, 1000)
    require(F(1, E**3) + 2 + F(1, E) < second_moment_bound, "E m_2 <= 2.016")
    moments = F(284, 100)
    require(F(1, E) + second_moment_bound / (1 - q) < moments, "E sum |m_j| < 2.84")

    c = F(9, 4)
    require(2 + F(16, E) <= c, "l/E <= 9/4")
    r_u2 = 4*c/E
    require(r_u2 == F(9, 64), "short r_u^2 <= 9/64")
    # The coefficient c^3 in E U_4 follows from U_4<=l^3/d^2.
    d1 = 2 / (1 - F(1, 15)) + c**3 / (2 * (1 - r_u2))
    d1_claim = F(44, 5)
    require(d1 < d1_claim, "E D_1 < 8.8")
    x = d1_claim/E
    require(x == F(11, 80), "exponential argument at E=64")
    _, exp_upper = exp_bounds(x, 1)
    require(exp_upper * (1 + moments/E) - 1 < F(1, 5), "short error < 1/5")

    require(a_upper(8) <= F(5, 4), "short A <= 5/4 through h=8")
    require(a_upper(16) <= F(3, 2) < 2, "short A <= 3/2 through h=16")
    # At A<=2, terms from A^2/2 onward decrease, P_1>=-1, and P_2<=1.
    # Also P_2=(A-1)^2/2+1/2, so P_3'=-P_2<0.
    a = F(5, 4)
    p3 = 1 - a + a*a/2 - a**3/6
    require(p3 == F(79, 384) and p3 > F(1, 5), "short P_3(5/4) > 1/5")
    require(F(1, 2) > F(1, 5), "short P_2 >= 1/2")
    # Odd orders >=5 lose at most the first omitted term, bounded by A^6/6!.
    a = F(3, 2)
    _, exp_upper = exp_bounds(a, 8)
    require(exp_upper < F(9, 2), "exp(-3/2) > 2/9")
    require(a**6 / factorial(6) < F(1, 60), "short first omitted term < 1/60")
    require(F(2, 9) - F(1, 60) > F(1, 5), "short odd orders > 1/5")
    print(f"PASS short range, E D_1 <= {d1}, P_3(5/4) = {p3}")


def long_range(tamper):
    s = F(3, 2)
    log_lower, _ = log_bounds(s, 2)
    require(log_lower > F(2, 5), "log(3/2) > 2/5")
    # For j<=2e, 4(e+j+1)/d <= 4(3/E+1/E^2), decreasing with E.
    require(4*F(3*E + 1, E*E) < (1/s)**2, "long marginal moment radius < 2/3")
    require(s*s/15 < 1 and s*s*4/16 < 1, "long logarithm radius conditions")
    odd = F(2, E) * (s / (1 - s*s/15) + 1 / (1 - F(1, 15)))
    require(odd < F(9, 100), "sum of long odd bounds < 9/100")
    require(1 + s*s == F(13, 4), "coefficient of A is 13/4")

    rows = (
        (17, 22, F(6) if tamper else F(33, 5), F(34, 5)),
        (23, 32, F(8), F(46, 5)),
        (33, 48, F(11), F(66, 5)),
        (49, 80, F(17), F(98, 5)),
        (81, None, F(30), F(162, 5)),
    )
    next_lower = 17
    for lower, upper, claimed_rhs, claimed_lhs in rows:
        label = f"long row starting at h={lower}"
        require(lower == next_lower, f"{label} coverage")
        if upper is None:
            c, a = F(4), F(7)
        else:
            require(upper >= lower, f"{label} nonempty")
            c, a = 2 + F(upper, E), a_upper(upper)
            next_lower = upper + 1
        require(0 < c <= 4, f"{label} C in (0,4]")
        # c bounds l/E. Both geometric denominators are positive and
        # decrease with c. The numerator increases with c.
        require(1 - 9*c/64 > 0 and 1 - c/16 > 0, f"{label} positive denominators")
        rhs = F(13, 4)*a + F(9, 100)
        rhs += c**3/128 * (F(81, 16) / (1 - 9*c/64) + 1 / (1 - c/16))
        require(rhs < claimed_rhs, f"{label} RHS {rhs} < {claimed_rhs}")
        require(claimed_lhs == lower*F(2, 5), f"{label} LHS endpoint")
        require(claimed_rhs < claimed_lhs < lower*log_lower, f"{label} strict gap")
        print(f"PASS {label}, {rhs} < {claimed_rhs} < {claimed_lhs}")


def far_tail():
    # M e!/d^e <= (1+e/d) exp(e(e-1)/(2d)).
    # The exponent is <=1/2. e/d<=1/E at high dimension and <=1/5
    # for the second tail domain, where e>=5 and d>=e^2+2.
    _, exp_upper = exp_bounds(F(1, 2), 8)
    require((1 + F(1, E))*exp_upper < 2, "high-dimensional M factor < 2")
    require((1 + F(1, 5))*exp_upper < 2, "secondary tail M factor < 2")

    # After multiplying both expressions by E, their envelopes decrease:
    # 8 E r_t^2 <= 32 + 32/E^(3/2) + 8/E^3,
    # E*32ed/(d-1)^2 <= 32/(1-E^-2)^2.
    require(32 + F(32, E*8) + F(8, E**3) < 33, "high-dimensional 8r_t^2 < 33/E")
    require(32 / (1 - F(1, E*E))**2 < 33, "high-dimensional 32ed/(d-1)^2 < 33/E")
    require(F(33, E) < 1 and 2*F(33, E)**2 < 1, "high-dimensional tail for e>=2")

    # d>=40e, e>=5 gives e/d<=1/40 and 1/d<=1/200.
    # The rational 317/1000 bounds 2/sqrt(40) from above by squaring.
    root_upper = F(317, 1000)
    first, second = F(83, 100), F(81, 100)
    require(F(4, 40) < root_upper**2, "secondary tail square root")
    require(8*(root_upper + F(1, 200))**2 < first, "secondary tail 8r_t^2 < 0.83")
    require(F(32, 40) / (1 - F(1, 200))**2 < second, "secondary tail 32ed/(d-1)^2 < 0.81")
    require(first**5 + second**5 < 1, "secondary tail for e>=5")
    print("PASS high-dimensional and secondary far tails")


def residual_cap():
    # j<=e-1 and d>=e^2+2 give (d-2)/(2j+d-2)>=e^2/(e^2+2e-2).
    # Cross multiplication for >=2/3 gives (e-2)^2>=0.
    # L_j <= (1-(2/3)^2)/4, and d>=6.
    gap = F(11, 12) - F(1, 6)
    require(gap > 0 and 1 - F(2, 3)**2 < gap*gap, "residual r_t < 11/12")
    require(1 - F(11, 12)**2 > F(1, 7), "residual 1-r_t^2 > 1/7")
    delta = F(1, 16)
    require(1 / (1 - delta) < 4, "beta prefactor < 2")
    require(F(1, 7)*delta == F(1, 112), "residual Laplace decay constant")
    # M<=2^(d+e)<=4^(d-3) whenever d>=e+6. For e>=3,
    # e^2+2>=e+6 is weakest at e=3. Check the remaining pairs directly.
    require(3**2 + 2 >= 3 + 6, "d>=e+6 for e>=3")
    for d, expected in ((6, 27), (7, 35)):
        m = comb(d + 1, 2) + comb(d, 1)
        require(m == expected and m <= 4**(d - 3), f"residual M at e=2,d={d}")
    _, log2_upper = log_bounds(F(2), 3)
    require(log2_upper < 1, "log 2 < 1 for conversion to base two")
    require(2 * 112 == 224, "residual degree cap multiplier")
    require(63**2 + 2 <= E*E-1 < 64**2 + 2, "residual e<=63")
    require(40**2 + 2 >= 40*40, "secondary tail applies once e>=40")
    print("PASS fixed-pair residual degree cap")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tamper", action="store_true", help="lower the first long-row RHS bound to 6")
    args = parser.parse_args()
    radius_and_a()
    short_range()
    long_range(args.tamper)
    far_tail()
    residual_cap()
    print("PASS all numerical inequalities")


if __name__ == "__main__":
    main()
