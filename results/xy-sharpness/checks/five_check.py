"""Check five.json with exact return counts, Gaussian-tail arithmetic and margins."""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path
from moments import returns, bubble


def check(path):
    if not __debug__:
        raise SystemExit("enable assertions")
    data = json.loads(Path(path).read_text())
    assert data['dimension'] == 5 and data['last_index'] == 400
    n = data['last_index']
    r = returns(5, n)
    assert r[:3] == [1, Q(1, 10), Q(270, 10000)]
    m = bubble(r)
    g = sum(r)
    assert -(-g * 10**6 // 1) == data['partial_g_ceiling_millionths'], 'partial g'
    assert -(-m * 10**6 // 1) == data['partial_M_ceiling_millionths'], 'partial M'
    assert m > Q(1, 2) and (1+g*g)*(g*(g-1)+m) > Q(17,10)
    # For j >= 400, Gaussian part < .71/sqrt(j), outer part <= .01/sqrt(j).
    assert 5*Q(22,7)/32 < Q(71,100)**2
    assert Q(2,25)*20**3 >= 100 and Q(72,100)**5 < Q(1,5)
    tail = Q(8, 5*20)
    G, M, L, R = (Q(data[k]) for k in ('g_bound','M_bound','visit_bound','rate_factor'))
    assert g + tail/(2*n) < G == Q(29,25)
    assert m + tail < M == Q(2,3)
    assert 2*(G*(G-1)+M)/3 < L == Q(3,5)
    assert M < 2*Q(3,5)**2
    assert 1-L == R == Q(2,5)
    print("direct counts OK, old loss > 17/10, g <", G, "M <", M, "loss <", L, "rate", R)


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('five.json'))
