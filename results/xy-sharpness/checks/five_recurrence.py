"""Independent check via y H' = 5 y' H, H = y^5, y = sum z^i/(i!)^2."""
import sys
from fractions import Fraction
from math import factorial
from json import loads
from pathlib import Path


def check(source):
    if not __debug__:
        raise SystemExit("assertions required")
    c = loads(Path(source).read_text())
    assert (c["dimension"], c["last_index"]) == (5, 400)
    a = [1]
    green, bubble = Fraction(1), Fraction(0)
    for k in range(1, 401):
        # a[k] = (k!)^2 [z^k] H. Generate binomial coefficients by ratios.
        term, total = 1, 0
        for i in range(1, k+1):
            term = term * (k+1-i) // i
            total += (6*i-k)*a[k-i]*term**2
        assert total % k == 0
        a.append(total // k)
        prob = Fraction(factorial(2*k)*a[k], (10**k*factorial(k))**2)
        green += prob
        bubble += (2*k-1)*prob
    for value, name in [(bubble, "M"), (green, "g")]:
        up = c[f"partial_{name}_ceiling_millionths"]
        assert up-1 < value*1000000 <= up, "incorrect return sum " + name
    assert green > Fraction(115,100) and bubble > Fraction(58,100)
    # Rational endpoints of the analytic tail estimate in the appendix.
    assert 5*22*10000 < 71**2*32*7 and 2*20**3 > 25*100
    assert 5*72**5 < 100**5
    assert 25*(green + Fraction(1,10000)) < 29
    assert 3*(bubble + Fraction(2,25)) < 2
    assert 10*(29*4*3 + 625*2) < 9*625*3
    assert 25 < 3*9 and 3 + 2 == 5
    assert [c[key] for key in ("g_bound","M_bound","visit_bound","rate_factor")] == [
        "29/25", "2/3", "3/5", "2/5"]
    print("generating function OK, 400 positive indices and tail margins")


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("five.json"))
