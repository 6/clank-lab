"""Exact certificate for the triangle in dimension ten. Python 3.10+, no packages."""
from fractions import Fraction as F
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("checks require assertions (omit -O)")

weights = Path(__file__).with_name("weights.txt")
source = weights.parent.parent / "paper" / "paper.tex"
p, p1, r = F(1, 19), F(27, 500), F(47, 50)
reserve, precision, cutoff = 990000, 10**36, 10000
lengths = range(3, 10, 2)


def upper(x, scale=precision):
    return -(-x.numerator * scale // x.denominator)


def show(label, **data):
    print(label, *(f"{key}={upper(x, 10**9)}" for key, x in data.items()))


def tables():
    """Read all rows between each pair of booktabs rules in the paper."""
    data = []
    for block in source.read_text(encoding="utf-8").split(r"\midrule")[1:]:
        rows, end, _ = block.partition(r"\bottomrule")
        assert end
        cells = []
        for row in rows.strip().splitlines():
            assert row.endswith(r"\\")
            cells.append([entry.strip() for entry in row[:-2].split("&")])
        data.append(cells)
    assert len(data) == 3
    return data


paths, caps, coefficients = tables()


def polynomial():
    c, aux = {}, {}
    for line in weights.read_text().splitlines():
        tag, j, weight = map(int, line.split())
        assert tag in (0, 1) and 4 <= j <= (30 if tag else 59) and weight > 0
        table = (c, aux)[tag]
        assert j not in table
        table[j] = weight
    assert c[4] > 0

    # Clear D(1+x) to degree 60 on [a/D, b/D].
    def interval(a, b, D, test):
        coeff = [F(0)] * 61

        def term(value, j, left=a, right=b):
            for k in range(j + 1):
                factor = value * comb(j, k) * left**(j-k) * right**k * D**(60-j)
                for s in range(61-j):
                    coeff[s+k] += factor * comb(60-j, s)

        if test == "shift":
            for j, w in c.items():
                term(j*w/r, j+1)
            for j, w in aux.items():
                term(-6*w, 2*j, 2*a-D, 2*b-D)
        else:
            lam = F(9, 10) if test == "outer" else 1
            term(-reserve, 4)
            for j, w in c.items():
                term((j-3)*w, j)
                term(-lam*j*w/r, j+1)
            for j, w in aux.items():
                term(-F(w, 2**10), j)
                if test == "inner" and 2*a >= D:
                    term(w, 2*j, 2*a-D, 2*b-D)
        assert min(coeff) >= 0, (test, a, b, coeff.index(min(coeff)))

    interval(0, 19, 20, "outer")
    cuts = [0, 32, 48, 56, 60, 62, 63, 64]
    for a, b in zip(cuts, cuts[1:]):
        interval(a, b, 64, "inner")
        if a >= 32:
            interval(a, b, 64, "shift")
    columns = sorted(c.items())
    aux_rows = sorted(aux.items()) + [("", "")]
    assert len(columns) == 10 and len(aux_rows) == 5
    rows = [[format(n, ',') if n != '' else '' for n in left + right + last]
            for left, right, last in zip(columns[:5], columns[5:], aux_rows)]
    assert rows == coefficients, "coefficient table"
    return c


def start():
    matrix = ((1, 18, 0), (1, 17, 1), (1, 17, 0))
    w = (F(3610, 9)+F(19, 18), F(3610, 9), F(3610, 9)*19/20)
    for j, row in enumerate(matrix):
        assert w[j] == 1 + p*sum(n*v for n, v in zip(row, w))
    # Strict contraction in the weighted sup norm persists above p.
    return 1 + 20*p + p**2*(20*w[0]+360*w[1])


def cycle(n):
    """Counts of simple paths and marked vertices by distance class."""
    zero = (0,)*10
    goal = (1,) + zero[1:]
    bins = [0]*5
    stack = [((zero,), 1, 1)]
    while stack:
        path, axes, copies = stack.pop()
        x = path[-1]
        left = n+1-len(path)
        if x == goal:
            if left == 0:
                bins[0] += copies
                for z in path[1:]:
                    bins[min(4, sum(map(abs, z)))] += copies
            continue
        if sum(abs(s-t) for s, t in zip(x, goal)) > left:
            continue
        for j in range(min(10, axes+1)):
            for step in ((1, -1) if j < axes else (1,)):
                v = x[:j] + (x[j]+step,) + x[j+1:]
                if v not in path:
                    mult = 1 if j < axes else 2*(10-axes)
                    stack.append((path+(v,), max(axes, j+1), mult*copies))
    assert bins[0] > 0 and sum(bins[1:]) == n*bins[0]
    return bins


def returns():
    # Entries are (2i)! times the ten-axis product coefficients.
    row, den = [1]+[0]*10, 1
    q, exact = [precision], [1]
    for i in range(1, cutoff+1):
        new = [0]*12
        for k in range(10, -1, -1):
            value = (10-k)*new[k+1] + k*(2*i)*(2*i-1)*row[k-1]
            new[k], rem = divmod(value, i)
            assert rem == 0
        row = new
        den *= 400
        if i <= 5:
            exact.append(row[0])
        q.append(-(-row[0]*precision//den))
        assert 0 < q[-1] <= q[-2]
    return q, exact


def walks(q, exact, cycles):
    def raw(n):
        return sum((-19)**k*comb(n-k, k)*exact[n//2-k] for k in range(n//2+1))

    def closed(n):
        return raw(n)-raw(n-2)

    assert 2*F(9, 8)**10 < 7
    N = 4096
    B, L, Z, gamma = -p, -p, F(0), F(0)
    for i in range(1, N+1):
        ell = F(324*i-181, 180)
        mult = (ell**2-ell-F(361, 32400)-F(19*i, 50))/2
        top = F(q[i], precision)
        B += F(18, 19)*top
        L += F(18, 19)*ell*top
        Z += F(18, 19)*mult*F(q[i]-(mult < 0), precision)
        gamma += comb(2*i+1, 3)*top
    rows = []
    for n, bins in cycles.items():
        nb, rem = divmod(closed(n+1)+19*closed(n-1), 20)
        assert not rem and nb >= bins[0]
        removed = (nb-bins[0])*p**n
        B -= removed
        L -= n*removed
        Z -= comb(n, 2)*removed
        print("walks", n, nb, *bins)
        rows.append(list(map(str, (n, nb, *bins))))
    assert paths == rows, "walk table"
    # Lower endpoints use the same dominating measure with no tail.
    lo = B - F(18*N, 19*precision)
    ll = L - F(18*(N*(N+1)), 19*precision)  # ell <= 2i
    B += F(7, 4*N**4)
    L += F(14, 3*N**3)
    Z += F(7, N**2)
    gamma = F(18, 19)**4*(gamma + F(28, 3*N))
    assert 0 < lo <= B and B*2 < ll <= L and Z > 0
    show("walk", B=B, L=L, Z=Z, gamma=gamma)
    return (lo, B), (ll, L), Z, gamma


def distances(q, B, L):
    N = 512
    m2 = l2 = m3 = l3 = grad = F(0)
    for i in range(1, N+1):
        low, high = F(q[i]-1, precision), F(q[i+1], precision)
        v = ((1+F(1, 2*i+1))*high-low/10)*10/9
        w = ((1+F(1, i))*v-low/5)*5/4
        assert min(v, w) >= 0
        m2 += v*18/19
        m3 += w*18/19
        l2 += v*(324*i-19)/190
        l3 += w*(324*i-181)/190
        grad += F(q[i]*54*2*i*(2*i+1), 361*precision)
    def up(x):
        return F(upper(x), precision)
    m2, m3 = (up(x+F(7, 4*N**4)) for x in (m2, m3))
    l2, l3 = (up(x+F(14, 3*N**3)) for x in (l2, l3))
    G = (grad+F(7, 2*N**2)-20*p**2-800*p**4)/(20*p)
    l4 = l3+9*m3/10
    assert m2 >= m3 and l2 >= l4 and G > 0
    def cell(name, value):
        return "$" + name + r"\le 0." + str(upper(value, 10**9)).zfill(9) + "$"

    assert caps == [
        ["1", "$B$", "$L$"],
        ["2", cell("m_2", m2), cell("l_2", l2)],
        [r"odd $\ge3$", cell("m_3", m3), cell("l_3", l3)],
        [r"even $\ge4$", "$m_3$", cell("l_4", l4)],
    ], "distance table"
    show("distance", m2=m2, l2=l2, m3=m3, l3=l3, l4=l4, G=G)
    return (B, m2, m3, m3), (L, l2, l3, l4), G

def mass(cycles, Bpair, Lpair, Z, light, heavy, G, V):
    B, L = Bpair[1], Lpair[1]
    A, Bstar = 10*p*(1-p)**2, 20*p*(1-p)
    for m in range(21):
        g = 1-(1-p)**m
        a = p*m-g-p**2*(m-1)*g
        assert 0 <= comb(m, 2)-a/(p*(1-p))**2 <= F(comb(m, 3), 20)
    short = {n: bins[0]*p**n for n, bins in cycles.items()}
    def moment(bounds, degree):
        known = sum(n**degree*x for n, x in short.items())
        assert known <= bounds[0]
        return tuple(t-known for t in bounds)
    W, U = moment(Bpair, 0), moment(Lpair, 1)
    second = 2*Z+L-sum(n*n*x for n, x in short.items())
    # Chord products for the three weights are increasing in B and L.
    extra, extra_n = B*B/p, (2*L*B-B*B)/p
    for a, x in short.items():
        for b, y in short.items():
            if a+b <= 10:
                extra -= x*y/p
                extra_n -= (a+b-1)*x*y/p
    assert extra_n >= extra >= 0
    chord, cn = extra, extra_n
    for n, bins in cycles.items():
        add = (bins[1]-2*bins[0])*p**n
        assert add >= 0
        chord += add
        cn += n*add

    def tail(t, k, const, linear, ch):
        # (const + linear*n) times (intercept + slope*n).
        # Collect coefficients BEFORE selecting endpoints of W, U.
        adj, even, far, _ = t
        slope = (even+far)/2
        intercept = 2*(adj-far)-2*k*p*p+(far-even)/2
        assert adj >= far and linear*slope >= 0 and second >= 0
        assert 11*slope+intercept >= 0
        def select(a, bounds):
            return a*bounds[int(a >= 0)]
        return (select(const*intercept, W)
                + select(linear*intercept+const*slope, U)
                + linear*slope*second + ch*(adj-far))

    def total(t, k, const, linear, ch):
        cost = tail(t, k, const, linear, ch)
        for n, bins in cycles.items():
            part = sum(u*v for u, v in zip(bins[1:], t))-2*k*p*p*bins[0]
            assert part >= 0
            cost += (const+linear*n)*part*p**n
        return cost

    H = total(heavy, 2, 1, 0, extra)
    Hminus = total(heavy, 2, -1, 1, extra_n-extra)
    I = total(light, 1, 1, 0, extra)
    Iminus = total(light, 1, -1, 1, extra_n-extra)
    In = total(light, 1, 0, 1, extra_n)
    base = A*L+Bstar*B
    more = A*(In/p+cn)+Bstar*(I/p+chord)
    edges = 2*base+more
    pairs = base+F(21, 2)*more
    first = V*(A*(Hminus+I)+Bstar*H)
    triple = A*(H+Iminus+p*cn)/(60*p)
    multi = pairs*p*p*(light[1]+heavy[1])
    detour = edges*(L+B)/20
    e = first+triple+multi+detour
    d = A*G*(1+20*p*p/(1-p*p))+(40*A*G*(L+B)+2*G*edges)/20
    constant = Bstar*(1+B)
    assert min(first, triple, multi, detour, constant) > 0 and 0 < d < 20*p
    show("defect", first=first, triple=triple, multi=multi, detour=detour)
    show("envelope", constant=constant, e=e, d=d)
    return constant, e, d


def higher(c, q, lower, upper_chi, envelope):
    constant, e, d = envelope
    # Grid in tenths. Enclose both ends of the possible chi interval.
    x = int(lower*10)
    assert x > 0
    rows = {j: [q[i]*comb(2*i+j-3, j-1) for i in range(cutoff, 0, -1)]
            for j in c if j > 4}
    worst, cells, step = F(0), 0, 10**12
    while F(x, 10) < upper_chi:
        z = x+(2 if x < 1250 else 15 if x < 1500 else max(1, x//30))
        X = F(x, 10)
        mass_ratio = (constant+e*X)/(constant+(e+20*p-d)*X)
        y = upper(1-mass_ratio, step)
        assert 0 < mass_ratio < 1 and 0 < y < step
        square, divisor = y*y, step*step
        value = F(0)
        for j, row in rows.items():
            acc = 0
            for coeff in row:
                acc = coeff + (square*acc+divisor-1)//divisor
            value += c[j]*(mass_ratio**j*acc+q[-1])
        value *= F(z, 10)**4/(precision*c[4])
        if value > worst:
            worst, cell = value, (x, z)
        cells += 1
        x = z
    assert cells and worst > 0
    print("grid", cells, "worst cell (tenths)", cell)
    return worst


def main():
    c = polynomial()
    high = start()
    cycles = {n: cycle(n) for n in lengths}
    q, exact = returns()
    Bpair, Lpair, Z, gamma = walks(q, exact, cycles)
    B, L = Bpair[1], Lpair[1]
    T = B+L
    assert 2*p*T < 1+p
    m = (1-p)*T/(1+p-2*p*T)
    v = (1+p*m)/(1+p)
    w = 2*v-1
    rho = (1-p)*m+p*m*m+(1+p)**2*w*(w*Z+v*L)
    low = 19/(9*m+10*w*B)
    s = 1-(1-p**3)**18
    u = 2*s/(1+p1+(1-p1)*s)
    alpha = (1-p)/(1+p)**2
    b = r*alpha*(1-(1-p1)*u-p1*u*u)
    rate = alpha*(1-rho)
    assert 0 < w < v < 1 and 0 < low < high and 0 < b < rate
    window = 20*(p1-p)*b*low
    allowance = reserve*low*b*(rate-b)/(3*c[4])
    show("start", T=T, v=v, rho=rho, low=low, high=high, rate=rate, b=b)
    light, heavy, G = distances(q, B, L)
    envelope = mass(cycles, Bpair, Lpair, Z, light, heavy, G, v)
    remainder = higher(c, q, low, high, envelope)
    full = gamma+remainder
    show("check", window=window, higher=remainder, full=full, allowance=allowance)
    assert window > 1, "time window in (9)"
    assert full < allowance, "main comparison in (9)"
    print("PASS. Floor of positive gap in billionths:", int(10**9*(allowance-full)))


if __name__ == "__main__":
    print("All displayed rational values rounded up in billionths unless specified.")
    main()
