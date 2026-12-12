// P1's tree builder: writes the tree certificate described in checks/README.md.
// Double intervals with outward rounding; the interval operations are those of p1.cpp.
//
// A leaf is a closed box for z_0 = (x_{-1}, x_0) in the root square [-rho, rho]^2, rho = RN / 2^RK.
// A node of even depth is halved in x_0, of odd depth in x_{-1}; every corner is an exact dyadic number.
// The positions x_1, x_2, .. of the orbits through a box are enclosed by first-order forms in the
// two box coordinates with an interval remainder (as in p1.cpp), cut to [-R, R]: only bounded
// orbits matter, and they have |x_n| <= R.
//
//   E  no bounded orbit: the box itself, an enclosure of some x_j (j <= m + L + 1), or one of six
//      backward interval steps misses [-R - 1e-9, R + 1e-9].
//   B l  the block condition of the paper holds for every bounded orbit through the box:
//        with u = Pi(0, m) e, P = Pi(m, m + l), y = Pi(0, l) e, M = Pi(l, l + m), e = (1, 0),
//          A  <= |P u| / |u|,  N >= Frobenius norm of P,  Gy <= |M y| / |y|,  Ge <= |M e|,
//          B := A sqrt(1 - sigma^2) - N sigma >= g (1 + 1e-6),
//          b^l sigma / (A B) + b^m / (Gy Ge) <= sigma (1 - 1e-6).
//        A, Gy, Ge are products of one-step lower bounds of |D_j w| / |w| over an arc of directions
//        containing the direction of w for every orbit through the box. An arc is an interval of
//        p = xi_{n-1} / xi_n or of q = xi_n / xi_{n-1}; one step takes p to q' = t + b p, and q to
//        q' = t + b / q, or to p' = q / (t q + b) when the q-interval contains 0.
//   C  neither, at depth DMAX.
// No transcendental function is used: the cone is given by sigma, the sine of its half-angle.
//
// Usage: p1tree AN AD BN BD M L GN GD SN SD RN RK DMAX OUT
// Prints the leaf counts and writes the certificate to OUT.
#define main p1_main
#include "p1.cpp"
#undef main
#include <cstdint>

static int M_, L_, DMAX;
static I IG, IS, ICOS, IBM;                           // g, sigma, sqrt(1 - sigma^2), b^m
static double RHI, REM;                               // R and R + 1e-9, rounded up
static const int PADL = 6;
static const double MARGIN = 1e-6;

static inline double mul_dn(double a, double b) { return -((-a) * b); }     // rounded down
static inline double div_dn(double a, double b) { return -((-a) / b); }
static inline double sqrt_dn(double v) { return v > 0 ? std::nextafter(std::sqrt(v), 0.0) : 0.0; }
static inline bool has0(const I &a) { return !(lo(a) > 0 || a.hi < 0); }
static inline bool finite(const I &a) { return std::isfinite(a.nlo) && std::isfinite(a.hi); }

struct Arc { int chart; I v; bool wide; };            // chart 0: p = xi_{n-1} / xi_n; chart 1: q = xi_n / xi_{n-1}

static Arc arc_step(const Arc &a, const I &t) {
    if (a.wide) return a;
    Arc r{1, pt(0.0), false};
    if (a.chart == 0) r.v = add(t, mul(IB, a.v));                     // q' = t + b p
    else if (!has0(a.v)) r.v = add(t, mul(IB, inv(a.v)));             // q' = t + b / q
    else {
        I den = add(mul(t, a.v), IB);                                 // p' = q / (t q + b)
        if (has0(den)) { r.wide = true; return r; }
        r.chart = 0; r.v = mul(a.v, inv(den));
    }
    if (!finite(r.v)) r.wide = true;
    return r;
}
// lower bound of |(t u + b v, u)| / |(u, v)| over the directions of the arc and t in the interval
static double growth_lo(const Arc &a, const I &t) {
    if (a.wide) return 0.0;
    I v = a.v; int chart = a.chart;
    if (!has0(v) && std::min(std::fabs(lo(v)), std::fabs(v.hi)) > 1.0) { v = inv(v); chart = 1 - chart; }
    double num, den;
    if (chart == 0) {                                 // (1, p) goes to (t + b p, 1)
        num = lo(add(sqr(add(t, mul(IB, v))), ONE)); den = add(ONE, sqr(v)).hi;
    } else {                                          // (q, 1) goes to (t q + b, q)
        num = lo(add(sqr(add(mul(t, v), IB)), sqr(v))); den = add(sqr(v), ONE).hi;
    }
    if (!(num > 0) || !std::isfinite(den)) return 0.0;
    return sqrt_dn(div_dn(num, den));
}

static char classify(const I &bm, const I &b0, int &lfound) {
    lfound = 0;
    if (lo(b0) > REM || b0.hi < -REM || lo(bm) > REM || bm.hi < -REM) return 'E';
    {                                                 // backward: x_{k-2} = (x_k - 1 + a x_{k-1}^2) / b
        I xk = b0, xk1 = bm;
        for (int j = 0; j < PADL; j++) {
            I prev = divpos(add(sub(xk, ONE), mul(IA, sqr(xk1))), IB);
            if (lo(prev) > REM || prev.hi < -REM) return 'E';
            if (!(width(prev) <= 1.0)) break;
            xk = xk1; xk1 = prev;
        }
    }
    const int n = M_ + L_ + 1;
    std::vector<I> F(n + 1);                          // F[i] encloses x_i for the bounded orbits through the box
    const I all{RHI, RHI};
    auto cut = [&](I e) { if (!(e.nlo <= RHI)) e.nlo = RHI; if (!(e.hi <= RHI)) e.hi = RHI; return e; };
    F[0] = cut(b0);
    {
        double cm = mid(bm), c = mid(b0);
        double dm = 0, d = rad(b0, c), fm = rad(bm, cm), f = 0, rm = 0, r = 0;
        bool lost = false;
        for (int i = 0; i < n; i++) {
            if (lost) { F[i + 1] = all; continue; }
            double sl = std::fabs(d) + std::fabs(f);
            I h = scale(sqr(pt(sl)), 0.5);
            I Cn = sub(add(ONE, scale(IB, cm)), mul(IA, add(sqr(pt(c)), h)));
            I Dn = add(scale(scale(IA, c), -2 * d), scale(IB, dm));
            I Fn = add(scale(scale(IA, c), -2 * f), scale(IB, fm));
            double cn = mid(Cn), dn = mid(Dn), fn = mid(Fn);
            double rn = IA.hi * (h.hi + 2 * (std::fabs(c) + sl) * r + r * r) + IB.hi * rm + rad(Cn, cn) + rad(Dn, dn) + rad(Fn, fn);
            cm = c; dm = d; fm = f; rm = r; c = cn; d = dn; f = fn; r = rn;
            double e = std::fabs(d) + std::fabs(f) + r;
            if (!(e < 1e100) || !(std::fabs(c) < 1e100)) { lost = true; F[i + 1] = all; continue; }
            I enc = I{e - c, c + e};
            if (lo(enc) > REM || enc.hi < -REM) return 'E';
            F[i + 1] = cut(enc);
        }
    }
    auto T = [&](int pos) { return scale(mul(IA, F[pos]), -2.0); };
    std::vector<double> lg(n);                        // one-step growth of the reference planted at time 0
    {
        Arc a{0, pt(0.0), false};
        for (int j = 0; j < n; j++) { I t = T(j); lg[j] = growth_lo(a, t); a = arc_step(a, t); }
    }
    double A = 1.0;
    I p11 = ONE, p12 = pt(0.0), p21 = pt(0.0), p22 = ONE, bl = ONE;
    for (int l = 1; l <= L_; l++) {
        I t = T(M_ + l - 1);
        I n11 = add(mul(t, p11), mul(IB, p21)), n12 = add(mul(t, p12), mul(IB, p22));
        p21 = p11; p22 = p12; p11 = n11; p12 = n12;
        bl = mul(bl, IB);
        A = mul_dn(A, lg[M_ + l - 1]);
        if (!(A > 1e-300)) break;
        double N = std::sqrt(mag(p11) * mag(p11) + mag(p12) * mag(p12) + mag(p21) * mag(p21) + mag(p22) * mag(p22));
        double Bl = -(N * IS.hi - mul_dn(A, lo(ICOS)));               // A sqrt(1 - sigma^2) - N sigma, rounded down
        if (!(Bl >= IG.hi * (1 + MARGIN))) continue;
        double Gy = 1.0;
        for (int j = l; j < l + M_; j++) Gy = mul_dn(Gy, lg[j]);
        Arc e{0, pt(0.0), false}; double Ge = 1.0;
        for (int j = 0; j < M_; j++) { I tt = T(l + j); Ge = mul_dn(Ge, growth_lo(e, tt)); e = arc_step(e, tt); }
        if (!(Gy > 1e-300) || !(Ge > 1e-300)) continue;
        double s1 = (bl.hi * IS.hi) / mul_dn(A, Bl), s2 = IBM.hi / mul_dn(Gy, Ge);
        if (s1 + s2 <= mul_dn(lo(IS), 1 - MARGIN)) { lfound = l; return 'B'; }
    }
    return 'C';
}

static std::vector<uint32_t> leaves;                  // kind | depth << 8 | l << 16
static long n_e, n_b, n_c;
static std::vector<long> hist_l;
static double core_area;

static void build(double ml, double mh, double zl, double zh, int depth) {
    int l;
    char k = classify(I{-ml, mh}, I{-zl, zh}, l);
    if (k == 'C' && depth < DMAX) {
        if (depth % 2 == 0) {
            double c = 0.5 * (zl + zh);
            if (!(c > zl && c < zh && c - zl == zh - c)) { fprintf(stderr, "midpoint not exact at depth %d\n", depth); exit(5); }
            build(ml, mh, zl, c, depth + 1); build(ml, mh, c, zh, depth + 1);
        } else {
            double c = 0.5 * (ml + mh);
            if (!(c > ml && c < mh && c - ml == mh - c)) { fprintf(stderr, "midpoint not exact at depth %d\n", depth); exit(5); }
            build(ml, c, zl, zh, depth + 1); build(c, mh, zl, zh, depth + 1);
        }
        return;
    }
    leaves.push_back((uint32_t)k | (uint32_t)depth << 8 | (uint32_t)l << 16);
    if (k == 'E') n_e++;
    else if (k == 'B') { n_b++; hist_l[l]++; }
    else { n_c++; core_area += (mh - ml) * (zh - zl); }
}

int main(int argc, char **argv) {
    if (argc != 15) { fprintf(stderr, "usage: p1tree AN AD BN BD M L GN GD SN SD RN RK DMAX OUT\n"); return 2; }
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "cannot set the rounding mode\n"); return 3; }
    volatile double one = 1.0, third = 3.0;
    if (one / third == -((-one) / third)) { fprintf(stderr, "the rounding mode is not honoured\n"); return 3; }
    volatile double v[13];
    for (int i = 5; i <= 13; i++) {
        v[i - 1] = atof(argv[i]);
        if (v[i - 1] != std::floor(v[i - 1]) || v[i - 1] <= 0 || v[i - 1] > 9e15) { fprintf(stderr, "arguments 5 to 13 are positive integers below 9e15\n"); return 2; }
    }
    I an, ad, bn, bd;
    if (!enclose_int(argv[1], an) || !enclose_int(argv[2], ad) || !enclose_int(argv[3], bn) || !enclose_int(argv[4], bd)) {
        fprintf(stderr, "a = AN/AD, b = BN/BD with positive integers of at most 38 digits\n"); return 2;
    }
    IA = divpos(an, ad); IB = divpos(bn, bd); ONE = pt(1.0);
    M_ = (int)v[4]; L_ = (int)v[5];
    IG = I{(-v[6]) / v[7], v[6] / v[7]}; IS = I{(-v[8]) / v[9], v[8] / v[9]};
    int rk = (int)v[11]; DMAX = (int)v[12];
    if (M_ > 64 || L_ > 200 || rk > 40 || DMAX > 96 || !(IB.hi < 1) || !(IS.hi < 1) || !(lo(IG) > 1)) { fprintf(stderr, "argument out of range\n"); return 2; }
    double rho = std::ldexp(v[10], -rk);                              // exact
    I opb = add(ONE, IB);
    RHI = (opb.hi + std::sqrt(sqr(opb).hi + 4 * IA.hi)) / (2 * lo(IA));
    REM = RHI + 1e-9;
    if (!(rho >= RHI)) { fprintf(stderr, "the root square does not contain [-R, R]^2\n"); return 2; }
    ICOS = sub(ONE, sqr(IS));
    ICOS = I{-sqrt_dn(lo(ICOS)), std::sqrt(ICOS.hi)};
    IBM = ONE; for (int k = 0; k < M_; k++) IBM = mul(IBM, IB);
    hist_l.assign(L_ + 2, 0);
    clock_t c0 = clock();
    build(-rho, rho, -rho, rho, 0);
    double cpu = (double)(clock() - c0) / CLOCKS_PER_SEC;
    printf("a %s/%s b %s/%s m %d L %d g %s/%s sigma %s/%s root %s/2^%d depth %d R <= %.17g\n", argv[1], argv[2], argv[3], argv[4], M_, L_, argv[7], argv[8], argv[9], argv[10], argv[11], rk, DMAX, RHI);
    printf("leaves %zu empty %ld block %ld core %ld core_area %.6e tree_cpu_s %.2f\n", leaves.size(), n_e, n_b, n_c, core_area, cpu);
    printf("block length l: count\n");
    for (int l = 1; l <= L_; l++) if (hist_l[l]) printf(" %d:%ld", l, hist_l[l]);
    printf("\n");
    FILE *f = fopen(argv[14], "w");
    if (!f) { perror(argv[14]); return 1; }
    fprintf(f, "henon-tree 1\na %s %s\nb %s %s\nroot %s %s\nm %d\ng %s %s\nsigma %s %s\nleaves %zu\n", argv[1], argv[2], argv[3], argv[4], argv[11], argv[12], M_, argv[7], argv[8], argv[9], argv[10], leaves.size());
    for (uint32_t x : leaves) {
        char k = (char)(x & 255); int d = (x >> 8) & 255, l = x >> 16;
        if (k == 'B') fprintf(f, "B %d %d\n", d, l); else fprintf(f, "%c %d\n", k, d);
    }
    fprintf(f, "end\n");
    if (fclose(f) != 0) { perror(argv[14]); return 1; }
    return 0;
}
