// P1: rigorous search for the fixed points of H^p on the whole square.
//
// Map: x_{n+1} = 1 - a x_n^2 + b x_{n-1} with a = AN/AD, b = BN/BD exactly (integers on the
// command line). Unknowns x_0 .. x_{p-1}; F_k(x) = x_{k+1} + a x_k^2 - b x_{k-1} - 1, indices
// modulo p. The zeros of F are the fixed points z_0 = (x_{p-1}, x_0) of H^p with their orbits;
// all of them lie in [-R, R]^p, R = ((1+b) + sqrt((1+b)^2 + 4a)) / (2a) rounded up.
//
// Arithmetic: double intervals with outward rounding. The rounding mode is upward throughout the
// computation (it changes only while a lower bound is printed and inside the optional
// ball-arithmetic step); an interval [lo, hi] is stored as (-lo, hi), so that every bound is
// obtained by an operation rounded upward. a, b, R and 1 + (-b)^p are intervals.
// Compile with: g++ -O2 -frounding-math -ffp-contract=off   (never -ffast-math).
//
// Search, depth first on boxes X = X_0 x .. x X_{p-1}:
//   contract  x_{k+1} in 1 - a X_k^2 + b X_{k-1};  x_{k-1} in (X_{k+1} - 1 + a X_k^2)/b;
//             x_k^2 in (1 - X_{k+1} + b X_{k-1})/a; from a work list;
//   forms     first-order forms started at the box of z_0 enclose x_1, x_2, ..;
//   branch    split at 0 the x_k nearest to x_0 whose interval contains 0, else bisect the widest;
//   Krawczyk  B = box m +- r around X. With C an approximate inverse of J(m), every zero in B lies in
//             K = m - C F(m) + E [-r, r] - a C [0, r^2],  E an interval matrix containing I - C J(m).
//             K misses X: no zero in X.  K inside B and  sum_j (|E_ij| + 2a|C_ij| r_j) r_j < r_i
//             for all i: g(x) = x - C F(x) maps B into itself and contracts in the norm weighted by
//             r, and C is invertible, so B holds exactly one zero; it lies in K.
//   trace     the box is tightened by further Krawczyk steps and tr DH^p is enclosed over it, by the
//             product of the p matrices and, when that is wide, also by the eigenvalue along an
//             invariant direction (see riccati): |tr| > 1 + (-b)^p proves a saddle, |tr| < 1 + (-b)^p a sink.
// A box that reaches width 1e-11 undecided, or a zero whose trace enclosure decides neither, is
// "unproved": the run then proves nothing for that period.
//
// Counting: the boxes of the search before contraction ("cells") tile the root box. A zero is
// counted at the cell its enclosure meets. If every enclosure lies in the interior of its cell
// ("edge" = 0), each zero is counted exactly once.
//
// Usage: p1 AN AD BN BD PMIN PMAX [POINTS|- [SLICE NSLICES [CERT|- [LISTS|- [sample|filter|- [K N]]]]]]
// SLICE/NSLICES restricts x_0 to one of NSLICES equal parts of [-R, R] (slices share faces).
// CERT is a tree certificate in the format of checks/README.md. With it only the zeros whose point
// z_0 = (x_{p-1}, x_0) lies in a CORE leaf are searched for: a search box whose (x_{p-1}, x_0) face
// meets no CORE leaf is left out ("cut"), a small face is shrunk to the hull of its parts in CORE
// leaves, and a proved zero whose enclosure meets no CORE leaf is not counted ("dropped"). The
// certificate is used only as a list of rectangles; nothing about its E and B leaves is assumed.
// "sample" keeps only the CORE leaves in the selected depth-24 cells of checks/README.md.
// K N (1 <= K <= N) keeps only the CORE leaves of part K of N: those whose index i among all leaf
// lines (0 for the first) has floor((K-1) L / N) <= i < floor(K L / N), L the number of leaves.
// The union of the N parts is CORE; a zero on a common edge may be found from two parts.
// "filter" is the control: the whole square is searched and the same zeros are listed.
// "in_empty" counts proved zeros whose enclosure meets only EMPTY leaves; a true certificate
// allows none. LISTS receives the Z and U lines of checks/README.md (bounds in hexadecimal).
// Columns: period, found, saddles, sinks, unproved, edge, outside (zeros met from a neighbouring
// cell, not counted there), smallest lower bound of ln|trace|/p and of |trace| over saddles, zeros
// decided only by the second trace enclosure, largest width of a trace enclosure relative to
// |trace|, largest width of a final box, nodes, Krawczyk calls, calls of the ball-arithmetic step
// (0 unless compiled with -DP1_ARB, which needs p1arb.cpp and FLINT), CPU seconds, then dropped,
// cut and in_empty (0 without CERT).
// Lower bounds are printed rounded down, everything else rounded up.
// p1 selftest N prints N random operations of every kind in hexadecimal for an exact outside check.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <vector>

struct I { double nlo, hi; };                       // the interval [-nlo, hi]
static inline double lo(const I &x) { return -x.nlo; }
static inline I pt(double v) { return I{-v, v}; }
static inline I add(const I &a, const I &b) { return I{a.nlo + b.nlo, a.hi + b.hi}; }
static inline I sub(const I &a, const I &b) { return I{a.nlo + b.hi, a.hi + b.nlo}; }
static inline I mul(const I &a, const I &b) {
    double al = -a.nlo, bl = -b.nlo;
    double n1 = a.nlo * bl, n2 = a.nlo * b.hi, n3 = (-a.hi) * bl, n4 = (-a.hi) * b.hi;      // each >= -(product), rounded up
    double h1 = al * bl, h2 = al * b.hi, h3 = a.hi * bl, h4 = a.hi * b.hi;
    return I{std::max(std::max(n1, n2), std::max(n3, n4)), std::max(std::max(h1, h2), std::max(h3, h4))};
}
static inline I scale(const I &a, double c) {        // c exact
    return c >= 0 ? I{a.nlo * c, a.hi * c} : I{a.hi * (-c), a.nlo * (-c)};
}
static inline I sqr(const I &a) {
    double al = -a.nlo;
    if (al >= 0) return I{a.nlo * al, a.hi * a.hi};
    if (a.hi <= 0) return I{(-a.hi) * a.hi, a.nlo * a.nlo};
    return I{0.0, std::max(a.nlo * a.nlo, a.hi * a.hi)};
}
static inline I divpos(const I &a, const I &b) {     // b > 0
    double bl = -b.nlo, al = -a.nlo;
    double nl = al >= 0 ? a.nlo / b.hi : a.nlo / bl;  // -(al / (al >= 0 ? b.hi : bl)), rounded up
    double h = a.hi >= 0 ? a.hi / bl : a.hi / b.hi;
    return I{nl, h};
}
static inline I inv(const I &a) {                    // 0 not in a
    return I{(-1.0) / a.hi, 1.0 / (-a.nlo)};
}
static inline double mag(const I &a) { return std::max(a.nlo, a.hi); }
static inline double mid(const I &a) { return 0.5 * (a.hi - a.nlo); }
static inline double rad(const I &a, double m) { return std::max(m + a.nlo, a.hi - m); }   // rounded up; [m - rad, m + rad] contains a
static inline double width(const I &a) { return a.hi + a.nlo; }

// decimal text of v with the last digit rounded down (printf follows the rounding mode)
static const char *down(double v, const char *fmt, int slot = 0) {
    static char buf[4][40];
    fesetround(FE_DOWNWARD); snprintf(buf[slot], sizeof buf[slot], fmt, v); fesetround(FE_UPWARD);
    return buf[slot];
}

// A positive integer written in decimal, 1 to 38 digits: an interval that contains it. The number is
// read exactly into 128 bits and summed from four 32-bit pieces, each an exact double; the sum is
// exact when the number is below 2^53 and rounded outward otherwise.
static bool enclose_int(const char *s, I &out) {
    unsigned __int128 v = 0; int nd = 0;
    for (const char *c = s; *c; c++, nd++) {
        if (*c < '0' || *c > '9' || nd >= 38) return false;
        v = v * 10 + (unsigned)(*c - '0');
    }
    if (nd == 0 || v == 0) return false;
    out = pt(0.0);
    for (int k = 0; k < 4; k++) {
        double piece = (double)(uint32_t)(v >> (32 * k));              // exact
        out = add(out, pt(std::ldexp(piece, 32 * k)));                  // ldexp exact
    }
    return true;
}
// Do N1/D1 and N2/D2, positive integers in decimal, denote the same rational? Decided exactly when
// the cross products fit in 128 bits (at most 19 digits each), and by equal text otherwise.
static bool same_ratio(const char *n1, const char *d1, const char *n2, const char *d2) {
    if (strlen(n1) <= 19 && strlen(d1) <= 19 && strlen(n2) <= 19 && strlen(d2) <= 19) {
        unsigned __int128 a = 0, b = 0, c = 0, d = 0;
        for (const char *p = n1; *p; p++) a = a * 10 + (unsigned)(*p - '0');
        for (const char *p = d1; *p; p++) b = b * 10 + (unsigned)(*p - '0');
        for (const char *p = n2; *p; p++) c = c * 10 + (unsigned)(*p - '0');
        for (const char *p = d2; *p; p++) d = d * 10 + (unsigned)(*p - '0');
        return a * d == c * b;
    }
    return !strcmp(n1, n2) && !strcmp(d1, d2);
}

static I IA, IB, IR, ONE;                             // a, b, R, 1
static int P;
static std::vector<int> order, fold;
static long n_nodes, n_kraw, n_found, n_saddle, n_sink, n_unproved, n_edge, n_outside, n_second, n_arb;
static double min_expo, min_atr, max_relw, max_wT;
static FILE *points;
static std::vector<char> inq_buf;
typedef std::vector<I> Box;

// work-list contraction; false if the box is proved empty of zeros
static bool contract(Box &X, std::vector<int> &q, std::vector<char> &inq) {
    const int p = P;
    auto push = [&](int v) {
        int e[3] = {v ? v - 1 : p - 1, v, v + 1 == p ? 0 : v + 1};
        for (int i = 0; i < 3; i++) if (!inq[e[i]]) { inq[e[i]] = 1; q.push_back(e[i]); }
    };
    auto tighten = [&](int v, const I &n) -> int {    // -1 empty, 1 changed enough, 0 otherwise
        I &x = X[v];
        double nnlo = std::min(x.nlo, n.nlo), nhi = std::min(x.hi, n.hi);
        if (-nnlo > nhi) return -1;
        double ow = width(x), nw = nhi + nnlo;
        bool sign = (lo(x) < 0 && x.hi > 0) && (-nnlo >= 0 || nhi <= 0);
        x.nlo = nnlo; x.hi = nhi;
        return (sign || nw < 0.9 * ow) ? 1 : 0;
    };
    size_t head = 0; bool ok = true;
    while (head < q.size()) {
        int k = q[head++]; inq[k] = 0;
        if (!ok) continue;
        int km = k ? k - 1 : p - 1, kp = k + 1 == p ? 0 : k + 1;
        I s = sqr(X[k]), as = mul(IA, s);
        int r = tighten(kp, add(sub(ONE, as), mul(IB, X[km])));
        if (r < 0) { ok = false; continue; }
        if (r) push(kp);
        r = tighten(km, divpos(add(sub(X[kp], ONE), as), IB));
        if (r < 0) { ok = false; continue; }
        if (r) push(km);
        I Q = divpos(add(sub(ONE, X[kp]), mul(IB, X[km])), IA);      // contains x_k^2
        if (Q.hi < 0) { ok = false; continue; }
        double r_hi = std::sqrt(Q.hi);                                 // rounded up
        double r_lo = lo(Q) > 0 ? std::nextafter(std::sqrt(lo(Q)), 0.0) : 0.0;   // one step below the upward root
        if (lo(X[k]) >= 0) r = tighten(k, I{-r_lo, r_hi});
        else if (X[k].hi <= 0) r = tighten(k, I{r_hi, -r_lo});
        else r = tighten(k, I{r_hi, r_hi});
        if (r < 0) { ok = false; continue; }
        if (r) push(k);
    }
    q.clear();
    return ok;
}

// first-order forms from the box of z_0 = (X[p-1], X[0]): x_i in c_i +- (|d_i| + |f_i| + rho_i) for 1 <= i <= p-2
static bool forms(Box &X, std::vector<int> &q) {
    const int p = P;
    double cm = mid(X[p - 1]), c = mid(X[0]);
    double dm = 0, d = rad(X[0], c), fm = rad(X[p - 1], cm), f = 0, rm = 0, r = 0;
    for (int i = 1; i < p - 1; i++) {
        double sl = std::fabs(d) + std::fabs(f);
        I h = scale(sqr(pt(sl)), 0.5);
        I Cn = sub(add(ONE, scale(IB, cm)), mul(IA, add(sqr(pt(c)), h)));
        I Dn = add(scale(scale(IA, c), -2 * d), scale(IB, dm));
        I Fn = add(scale(scale(IA, c), -2 * f), scale(IB, fm));
        double cn = mid(Cn), dn = mid(Dn), fn = mid(Fn);
        double rn = IA.hi * (h.hi + 2 * (std::fabs(c) + sl) * r + r * r) + IB.hi * rm + rad(Cn, cn) + rad(Dn, dn) + rad(Fn, fn);
        cm = c; dm = d; fm = f; rm = r; c = cn; d = dn; f = fn; r = rn;
        double e = std::fabs(d) + std::fabs(f) + r;                   // rounded up
        if (e > 0.05) break;
        I enc = I{e - c, c + e};                                      // [c - e, c + e], outward
        double nnlo = std::min(X[i].nlo, enc.nlo), nhi = std::min(X[i].hi, enc.hi);
        if (-nnlo > nhi) return false;
        if (nhi + nnlo < 0.9 * width(X[i])) { q.push_back(i - 1); q.push_back(i); q.push_back(i + 1 == p ? 0 : i + 1); }
        X[i].nlo = nnlo; X[i].hi = nhi;
    }
    std::sort(q.begin(), q.end()); q.erase(std::unique(q.begin(), q.end()), q.end());
    for (int e : q) inq_buf[e] = 1;
    return true;
}

// Krawczyk step on the box B = m +- r, where r_k >= rmin and B contains X.
// 0: no zero in X.  1: B holds exactly one zero, and T (inside B) contains it.
// 2: undecided; every zero of B lies in T.  3: no result (T is not set).
static int krawczyk(const Box &X, double rmin, Box &T) {
    const int p = P; n_kraw++;
    std::vector<double> Mx(p * p, 0.0), Y(p * p, 0.0), m(p), r(p);
    std::vector<I> Fm(p), E(p);
    for (int k = 0; k < p; k++) { m[k] = mid(X[k]); r[k] = std::max(rad(X[k], m[k]), rmin); }
    for (int k = 0; k < p; k++) {
        int km = k ? k - 1 : p - 1, kp = k + 1 == p ? 0 : k + 1, row = fold[k];
        Fm[k] = sub(sub(add(pt(m[kp]), mul(IA, sqr(pt(m[k])))), scale(IB, m[km])), ONE);
        Mx[row * p + fold[km]] += -IB.hi; Mx[row * p + row] += 2 * IA.hi * m[k]; Mx[row * p + fold[kp]] += 1; Y[row * p + row] = 1;
    }
    // approximate inverse by band elimination in the folded order (no rigour needed here)
    for (int c = 0; c < p; c++) {
        int i1 = std::min(c + 2, p - 1), j1 = std::min(c + 4, p - 1), piv = c;
        for (int i = c + 1; i <= i1; i++) if (std::fabs(Mx[i * p + c]) > std::fabs(Mx[piv * p + c])) piv = i;
        if (!(std::fabs(Mx[piv * p + c]) > 1e-280)) return 3;
        if (piv != c) {
            for (int j = c; j <= j1; j++) std::swap(Mx[c * p + j], Mx[piv * p + j]);
            for (int j = 0; j < p; j++) std::swap(Y[c * p + j], Y[piv * p + j]);
        }
        for (int i = c + 1; i <= i1; i++) {
            double f = Mx[i * p + c] / Mx[c * p + c]; if (f == 0) continue;
            for (int j = c; j <= j1; j++) Mx[i * p + j] -= f * Mx[c * p + j];
            for (int j = 0; j < p; j++) Y[i * p + j] -= f * Y[c * p + j];
        }
    }
    for (int c = p - 1; c >= 0; c--) {
        int j1 = std::min(c + 4, p - 1); double d = 1 / Mx[c * p + c];
        for (int l = 0; l < p; l++) {
            double v = Y[c * p + l];
            for (int j = c + 1; j <= j1; j++) v -= Mx[c * p + j] * Y[j * p + l];
            Y[c * p + l] = v * d;
        }
    }
    for (int i = 0; i < p * p; i++) if (!std::isfinite(Y[i])) return 3;
    bool inside = true, contr = true;
    T.assign(p, I{0, 0});
    for (int i = 0; i < p; i++) {
        const double *Ci = &Y[fold[i] * p];                           // C_ij = Ci[fold[j]]
        for (int j = 0; j < p; j++) E[j] = pt(i == j ? 1.0 : 0.0);
        I base = pt(m[i]);
        double up = 0, dn = 0, lip = 0;
        for (int l = 0; l < p; l++) {
            double c = Ci[fold[l]];
            int lm = l ? l - 1 : p - 1, lp = l + 1 == p ? 0 : l + 1;
            // row l of J(m): 1 at column l+1, 2a m_l at column l, -b at column l-1
            E[lp] = sub(E[lp], pt(c));
            E[l] = sub(E[l], scale(scale(IA, 2 * m[l]), c));
            E[lm] = add(E[lm], scale(IB, c));
            base = sub(base, scale(Fm[l], c));
            double q2 = IA.hi * r[l] * r[l];
            if (c > 0) dn += c * q2; else up += (-c) * q2;
            lip += 2 * IA.hi * std::fabs(c) * r[l] * r[l];
        }
        double e = 0;
        for (int j = 0; j < p; j++) { double g = mag(E[j]) * r[j]; e += g; lip += g; }
        I K = I{base.nlo + e + dn, base.hi + e + up};
        if (K.hi < lo(X[i]) || lo(K) > X[i].hi) return 0;            // every zero of X lies in K
        // K inside B, tested with bounds rounded towards the inside of B
        double bhi = -((-m[i]) - r[i]), bnlo = -(m[i] - r[i]);       // bhi <= m + r, -bnlo >= m - r
        if (!(K.hi <= bhi && K.nlo <= bnlo)) inside = false;
        if (!(lip < r[i])) contr = false;
        T[i] = K;
    }
    return (inside && contr) ? 1 : 2;
}

// encloses tr DH^p over the box T
static I trace(const Box &T) {
    const int p = P;
    I m00 = pt(1), m01 = pt(0), m10 = pt(0), m11 = pt(1);
    for (int k = 0; k < p; k++) {
        I t = scale(mul(IA, T[k]), -2.0);
        I n00 = add(mul(t, m00), mul(IB, m10)), n01 = add(mul(t, m01), mul(IB, m11));
        m10 = m00; m11 = m01; m00 = n00; m01 = n01;
    }
    return add(m00, m11);
}
static I detbound, detp;                              // enclose 1 + (-b)^p and (-b)^p

// A second enclosure of tr DH^p over the box T, without the growth of widths of a matrix product.
// A tangent vector (u_{k-1}, u_k) goes to (u_k, u_{k+1}), u_{k+1} = t_k u_k + b u_{k-1}, t_k = -2a x_k.
// For s_k = u_k / u_{k-1}: s_{k+1} = t_k + b / s_k. If an interval S_0 is mapped into itself by one
// turn k = 0 .. p-1 and no interval S_k on the way contains 0, the turn is continuous on S_0 and has
// a fixed point s* in its image, for every x in T: (1, s*) is an eigenvector of DH^p with the real
// eigenvalue mu = s_0 s_1 .. s_{p-1}. The other eigenvalue is (-b)^p / mu, so tr = mu + (-b)^p / mu.
static bool riccati(const Box &T, I &tr) {
    const int p = P;
    double s = 1.0;
    for (int turn = 0; turn < 4; turn++)
        for (int k = 0; k < p; k++) s = -2 * IA.hi * mid(T[k]) + IB.hi / s;
    if (!std::isfinite(s) || s == 0) return false;
    std::vector<I> S(p + 1);
    for (double rel = 1e-12; rel < 0.2; rel *= 100) {
        double d = std::fabs(s) * rel;
        S[0] = I{d - s, s + d};
        bool ok = true;
        for (int pass = 0; pass < 2 && ok; pass++) {  // second pass: start again from the image, to tighten
            for (int k = 0; k < p && ok; k++) {
                if (!(lo(S[k]) > 0 || S[k].hi < 0)) { ok = false; break; }
                S[k + 1] = add(scale(mul(IA, T[k]), -2.0), mul(IB, inv(S[k])));
            }
            if (!ok) break;
            if (pass == 0) {
                if (!(lo(S[p]) >= lo(S[0]) && S[p].hi <= S[0].hi)) ok = false;   // image inside S_0: fixed point in S[p]
                else S[0] = S[p];
            }
        }
        if (!ok) continue;
        I mu = S[0];
        for (int k = 1; k < p; k++) mu = mul(mu, S[k]);
        if (!(lo(mu) > 0 || mu.hi < 0)) return false;
        tr = add(mu, mul(detp, inv(mu)));
        return std::isfinite(tr.nlo) && std::isfinite(tr.hi);
    }
    return false;
}

static const char *QAN, *QAD, *QBN, *QBD;             // a = QAN/QAD, b = QBN/QBD exactly, as given

// ---- the tree certificate of checks/README.md, read for its CORE leaves ----
// Root square [-rho, rho]^2; a node of even depth is halved in x_0, of odd depth in x_{-1};
// leaves in depth-first order. Corners are exact dyadic numbers, so every comparison below is exact.
struct TNode { uint32_t second; char kind; };          // inner node: kind 'I', children id + 1 and second
struct TQ { double ml, mh, zl, zh; };                  // closed rectangle: x_{p-1} in [ml, mh], x_0 in [zl, zh]
static std::vector<TNode> tnodes;
static double trho, tface;
static bool use_cert, use_sample, use_filter;
static long n_dropped, n_cut, n_in_empty;
static long long part_k, part_n;                       // with part_n > 0: part part_k of part_n
static const double TAU = 1e-5;                      // see dfs
static FILE *lists;

static const char *load_cert(const char *path, double rhi) {       // returns an error text or null
    FILE *f = fopen(path, "r");
    if (!f) return "cannot open the certificate";
    long long rn, rk, m, gn, gd, sn, sd, nl; int ver; char an[40], ad[40], bn[40], bd[40];
    if (fscanf(f, "henon-tree %d a %39[0-9] %39[0-9] b %39[0-9] %39[0-9] root %lld %lld m %lld g %lld %lld sigma %lld %lld leaves %lld",
               &ver, an, ad, bn, bd, &rn, &rk, &m, &gn, &gd, &sn, &sd, &nl) != 13 || ver != 1) { fclose(f); return "bad certificate header"; }
    if (!same_ratio(an, ad, QAN, QAD) || !same_ratio(bn, bd, QBN, QBD)) { fclose(f); return "the certificate is for other parameters"; }
    if (rn <= 0 || rn > 1000000 || rk < 0 || rk > 40 || nl < 1) { fclose(f); return "bad certificate header"; }
    trho = std::ldexp((double)rn, -(int)rk);
    if (!(trho >= rhi)) { fclose(f); return "the root square does not contain [-R, R]^2"; }
    struct Open { uint32_t id; int state; };
    std::vector<Open> st; int depth = 0, deepest = 0, shallowest_core = 1000;
    tnodes.clear(); tnodes.reserve(2 * nl);
    for (long long i = 0; i < nl; i++) {
        char k; int d, l;
        if (fscanf(f, " %c %d", &k, &d) != 2 || (k == 'B' && fscanf(f, "%d", &l) != 1)) { fclose(f); return "bad leaf line"; }
        if ((k != 'E' && k != 'B' && k != 'C') || d < depth || d > 96 || (i > 0 && st.empty())) { fclose(f); return "the leaves do not form a tree"; }
        while (depth < d) { st.push_back(Open{(uint32_t)tnodes.size(), 0}); tnodes.push_back(TNode{0, 'I'}); depth++; }
        deepest = std::max(deepest, d);
        if (k == 'C') shallowest_core = std::min(shallowest_core, d);
        if (k == 'C' && part_n > 0 && (i < (long long)((__int128)(part_k - 1) * nl / part_n) || i >= (long long)((__int128)part_k * nl / part_n)))
            k = 'c';                                  // a CORE leaf of another part: not searched, and not EMPTY or BLOCK
        tnodes.push_back(TNode{0, k});
        while (!st.empty()) {
            if (st.back().state == 0) { st.back().state = 1; tnodes[st.back().id].second = (uint32_t)tnodes.size(); break; }
            st.pop_back(); depth--;
        }
    }
    char word[8] = "";
    if (!st.empty() || fscanf(f, "%7s", word) != 1 || strcmp(word, "end")) { fclose(f); return "the leaves do not form a tree"; }
    fclose(f);
    if ((deepest + 1) / 2 + 20 > 52) return "the tree is too deep for exact corners in doubles";
    if (use_sample && shallowest_core < 24) return "a CORE leaf is larger than a sample cell";
    tface = 64 * std::ldexp(2 * trho, -(deepest / 2));               // faces below this are replaced by their hull
    return nullptr;
}
// Does the closed rectangle meet a CORE leaf (of a selected cell, in sample mode) below node id?
// The rectangle meets the node's box. With hull, the hull of the intersections is accumulated.
static bool core_rec(uint32_t id, int depth, double bml, double bmh, double bzl, double bzh, const TQ &q, double *hull) {
    const TNode &n = tnodes[id];
    if (use_sample && depth == 24) {                   // cell (i, j) of side 2 rho / 4096; no CORE leaf is larger (load_cert)
        unsigned long long i = (unsigned long long)((bml + trho) / (2 * trho) * 4096), j = (unsigned long long)((bzl + trho) / (2 * trho) * 4096);
        if (!((uint32_t)((4099ULL * i + j) * 2654435761ULL) < (1u << 26))) return false;
    }
    if (n.kind != 'I') {
        if (n.kind != 'C') return false;
        if (hull) {
            hull[0] = std::min(hull[0], std::max(bml, q.ml)); hull[1] = std::max(hull[1], std::min(bmh, q.mh));
            hull[2] = std::min(hull[2], std::max(bzl, q.zl)); hull[3] = std::max(hull[3], std::min(bzh, q.zh));
        }
        return true;
    }
    bool hit = false;
    if (depth % 2 == 0) {
        double c = 0.5 * (bzl + bzh);
        if (q.zl <= c) { hit = core_rec(id + 1, depth + 1, bml, bmh, bzl, c, q, hull); if (hit && !hull) return true; }
        if (q.zh >= c) hit = core_rec(n.second, depth + 1, bml, bmh, c, bzh, q, hull) || hit;
    } else {
        double c = 0.5 * (bml + bmh);
        if (q.ml <= c) { hit = core_rec(id + 1, depth + 1, bml, c, bzl, bzh, q, hull); if (hit && !hull) return true; }
        if (q.mh >= c) hit = core_rec(n.second, depth + 1, c, bmh, bzl, bzh, q, hull) || hit;
    }
    return hit;
}
// kinds of the leaves the closed rectangle meets: 1 EMPTY, 2 BLOCK, 4 CORE (all cells, also in sample mode)
static int kinds_rec(uint32_t id, int depth, double bml, double bmh, double bzl, double bzh, const TQ &q) {
    const TNode &n = tnodes[id];
    if (n.kind != 'I') return n.kind == 'E' ? 1 : n.kind == 'B' ? 2 : 4;
    int k = 0;
    if (depth % 2 == 0) {
        double c = 0.5 * (bzl + bzh);
        if (q.zl <= c) k |= kinds_rec(id + 1, depth + 1, bml, bmh, bzl, c, q);
        if (q.zh >= c) k |= kinds_rec(n.second, depth + 1, bml, bmh, c, bzh, q);
    } else {
        double c = 0.5 * (bml + bmh);
        if (q.ml <= c) k |= kinds_rec(id + 1, depth + 1, bml, c, bzl, bzh, q);
        if (q.mh >= c) k |= kinds_rec(n.second, depth + 1, c, bmh, bzl, bzh, q);
    }
    return k;
}
static inline bool core_meets(const I &xm, const I &x0, double *hull) {
    TQ q{lo(xm), xm.hi, lo(x0), x0.hi};
    if (q.mh < -trho || q.ml > trho || q.zh < -trho || q.zl > trho) return false;
    return core_rec(0, 0, -trho, trho, -trho, trho, q, hull);
}

#ifdef P1_ARB
// The same Krawczyk step evaluated in ball arithmetic (Arb) with the exact a and b, for boxes that
// doubles leave undecided: int krawczyk_arb(const Box &X, Box &T), results as for krawczyk.
#include "p1arb.cpp"
#endif

// T encloses the one zero of a box B proved by a Krawczyk step; cell is the search cell.
static void close_zero(Box T, const Box &cell) {
    const int p = P;
    for (int it = 0; it < 12; it++) {                 // tighten: every zero of a box containing T lies in T2
        Box T2;
        double w = 0; for (int k = 0; k < p; k++) w = std::max(w, width(T[k]));
        int res = krawczyk(T, 0.0, T2);
        if (res == 0) { fprintf(stderr, "inconsistent: a proved zero was excluded\n"); exit(4); }
        if (res == 3) break;
        double w2 = 0;
        for (int k = 0; k < p; k++) {
            T[k].nlo = std::min(T2[k].nlo, T[k].nlo); T[k].hi = std::min(T2[k].hi, T[k].hi);
            if (lo(T[k]) > T[k].hi) { fprintf(stderr, "inconsistent: empty enclosure of a proved zero\n"); exit(4); }
            w2 = std::max(w2, width(T[k]));
        }
        if (w2 > 0.7 * w) break;
    }
#ifdef P1_ARB
    {                                                 // a wide final box is tightened once more in ball arithmetic
        double w = 0; for (int k = 0; k < p; k++) w = std::max(w, width(T[k]));
        if (w > 1e-12) {
            Box T2; n_arb++;
            int res = krawczyk_arb(T, T2);
            if (res == 0) { fprintf(stderr, "inconsistent: a proved zero was excluded\n"); exit(4); }
            if (res != 3) for (int k = 0; k < p; k++) {
                T[k].nlo = std::min(T2[k].nlo, T[k].nlo); T[k].hi = std::min(T2[k].hi, T[k].hi);
                if (lo(T[k]) > T[k].hi) { fprintf(stderr, "inconsistent: empty enclosure of a proved zero\n"); exit(4); }
            }
        }
    }
#endif
    bool meets = true, interior = true;
    for (int k = 0; k < p; k++) {
        if (lo(T[k]) > cell[k].hi || T[k].hi < lo(cell[k])) meets = false;
        if (!(lo(T[k]) > lo(cell[k]) && T[k].hi < cell[k].hi)) interior = false;
    }
    if (!meets) { n_outside++; return; }             // the zero is not in this cell; its own cell finds it
    if (use_cert) {
        TQ tq{lo(T[p - 1]), T[p - 1].hi, lo(T[0]), T[0].hi};
        // a proved zero all of whose leaves are EMPTY would contradict the certificate
        if (kinds_rec(0, 0, -trho, trho, -trho, trho, tq) == 1) n_in_empty++;
        if (!core_meets(T[p - 1], T[0], nullptr)) { n_dropped++; return; }           // z_0 is in no CORE leaf
    }
    I tr = trace(T), tr2;
    auto decided = [&](const I &t) { return lo(t) > detbound.hi || t.hi < -detbound.hi || (t.hi < lo(detbound) && lo(t) > -lo(detbound)); };
    bool first = decided(tr);
    if (!first || width(tr) > 1e-6 * mag(tr)) {
        if (riccati(T, tr2)) {
            tr.nlo = std::min(tr.nlo, tr2.nlo); tr.hi = std::min(tr.hi, tr2.hi);
            if (lo(tr) > tr.hi) { fprintf(stderr, "inconsistent: the two trace enclosures are disjoint\n"); exit(4); }
            if (!first && decided(tr)) n_second++;
        }
    }
    const char *kind;
    if (lo(tr) > detbound.hi || tr.hi < -detbound.hi) {
        kind = "SADDLE"; n_saddle++;
        double a = lo(tr) > 0 ? lo(tr) : -tr.hi;      // lower bound of |trace|
        min_expo = std::min(min_expo, std::log(a) / p * (1 - 1e-12));
        min_atr = std::min(min_atr, a);
        max_relw = std::max(max_relw, width(tr) / a);
    } else if (tr.hi < lo(detbound) && lo(tr) > -lo(detbound)) { kind = "SINK"; n_sink++; }
    else { kind = "UNPROVED"; n_unproved++; }
    n_found++;
    if (!interior) n_edge++;
    double wT = 0; for (int k = 0; k < p; k++) wT = std::max(wT, width(T[k]));
    max_wT = std::max(max_wT, wT);
    if (points) fprintf(points, "%d %.15f %.15f %s %.10g %s%s\n", p, mid(T[p - 1]), mid(T[0]), down(lo(tr), "%.10g"), tr.hi, kind, interior ? "" : " EDGE");
    if (lists) {                                      // a line of checks/README.md: Z p KIND TRLO TRHI and the box, exact
        fprintf(lists, "Z %d %s %a %a", p, kind[1] == 'N' ? "UNDECIDED" : kind, lo(tr), tr.hi);
        for (int k = 0; k < p; k++) fprintf(lists, " %a %a", lo(T[k]), T[k].hi);
        fputc('\n', lists);
    }
}

static void dfs(Box X, Box cell, std::vector<int> q, double kthr, double zform = 1e300) {
    const int p = P; n_nodes++;
    if (!contract(X, q, inq_buf)) return;
    if (p > 3) {
        double zw = std::max(width(X[p - 1]), width(X[0]));
        if (zw < 0.02 && zw < 0.5 * zform) {
            zform = zw;
            if (!forms(X, q)) return;
            if (!q.empty() && !contract(X, q, inq_buf)) return;
        }
    }
    if (use_cert && !use_filter) {                    // zeros with z_0 in no CORE leaf are not this search's business
        if (std::max(width(X[p - 1]), width(X[0])) <= tface) {
            double h[4] = {1e300, -1e300, 1e300, -1e300};
            if (!core_meets(X[p - 1], X[0], h)) { n_cut++; return; }
            bool ch = false;
            if (h[0] > lo(X[p - 1])) { X[p - 1].nlo = -h[0]; ch = true; }
            if (h[1] < X[p - 1].hi) { X[p - 1].hi = h[1]; ch = true; }
            if (h[2] > lo(X[0])) { X[0].nlo = -h[2]; ch = true; }
            if (h[3] < X[0].hi) { X[0].hi = h[3]; ch = true; }
            if (ch) {
                int e[4] = {(2 * p - 2) % p, p - 1, 0, 1 % p};
                std::vector<int> qq(e, e + 4); std::sort(qq.begin(), qq.end()); qq.erase(std::unique(qq.begin(), qq.end()), qq.end());
                for (int x : qq) inq_buf[x] = 1;
                if (!contract(X, qq, inq_buf)) return;
            }
        } else if (!core_meets(X[p - 1], X[0], nullptr)) { n_cut++; return; }
    }
    auto branch = [&](int v, double cut) {
        Box Y = X, D = cell; Y[v].hi = cut; D[v].hi = cut;
        int e[3] = {v ? v - 1 : p - 1, v, v + 1 == p ? 0 : v + 1};
        std::vector<int> qq(e, e + 3); std::sort(qq.begin(), qq.end()); qq.erase(std::unique(qq.begin(), qq.end()), qq.end());
        for (int x : qq) inq_buf[x] = 1;
        dfs(Y, D, qq, kthr, zform);
        Y = X; D = cell; Y[v].nlo = -cut; D[v].nlo = -cut;
        for (int x : qq) inq_buf[x] = 1;
        dfs(Y, D, qq, kthr, zform);
    };
    if (use_cert && !use_filter) {                    // the face (x_{p-1}, x_0) is bisected first, down to TAU: CORE is small
        double wm = width(X[p - 1]), w0 = width(X[0]);
        if (std::max(wm, w0) > TAU) { int v = w0 >= wm ? 0 : p - 1; branch(v, mid(X[v])); return; }
    }
    for (int idx : order) if (lo(X[idx]) < 0 && X[idx].hi > 0) { branch(idx, 0.0); return; }
    double wmax = 0; int kmax = 0;
    for (int k = 0; k < p; k++) { double w = width(X[k]); if (w > wmax) { wmax = w; kmax = k; } }
    for (int attempt = 0; (attempt < 3 && wmax < kthr) || wmax < 1e-11; attempt++) {   // a box below the floor width always gets a step on itself
        Box T;
        int res = krawczyk(X, wmax < 2e-9 ? 1e-9 : 0.0, T);
        if (res == 0) return;
        if (res == 1) { close_zero(T, cell); return; }
#ifdef P1_ARB
        if (wmax < 1e-8) {
            n_arb++;
            res = krawczyk_arb(X, T);
            if (res == 0) return;
            if (res == 1) { close_zero(T, cell); return; }
        }
#endif
        if (res == 3 || wmax < 2e-9) break;
        // undecided: every zero of X lies in T (and in X); continue with the intersection if it is much smaller
        double w2 = 0; int k2 = 0;
        for (int k = 0; k < p; k++) {
            X[k].nlo = std::min(X[k].nlo, T[k].nlo); X[k].hi = std::min(X[k].hi, T[k].hi);
            if (lo(X[k]) > X[k].hi) return;
            double w = width(X[k]); if (w > w2) { w2 = w; k2 = k; }
        }
        if (w2 > 0.6 * wmax) { wmax = w2; kmax = k2; break; }
        kthr = 0.25 * wmax; wmax = w2; kmax = k2;
    }
    if (wmax < 1e-11) {                               // floor: nothing is proved for this box
        n_unproved++;
        if (points) fprintf(points, "%d %.15f %.15f 0 0 UNPROVED FLOOR\n", p, mid(X[p - 1]), mid(X[0]));
        if (lists) { fprintf(lists, "U %d", p); for (int k = 0; k < p; k++) fprintf(lists, " %a %a", lo(X[k]), X[k].hi); fputc('\n', lists); }
        return;
    }
    branch(kmax, mid(X[kmax]));
}

static unsigned long long rng_state = 0x9E3779B97F4A7C15ULL;
static double rnd() {                                 // in (-1, 1), no rigour needed
    rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return ((double)(rng_state >> 11) / 9007199254740992.0) * 2 - 1;
}
static I rnd_interval() {
    double c = rnd() * std::pow(10.0, 3 * rnd()), w = std::fabs(rnd()) * std::pow(10.0, -8 + 8 * rnd());
    if (rnd() > 0.7) w = std::fabs(c) * 1e-15 * std::fabs(rnd());
    return I{w - c, c + w};
}
static void put(const char *op, const I &a, const I &b, const I &r) {
    printf("%s %a %a %a %a %a %a\n", op, lo(a), a.hi, lo(b), b.hi, lo(r), r.hi);
}
static int selftest(long n) {
    for (long i = 0; i < n; i++) {
        I a = rnd_interval(), b = rnd_interval();
        put("add", a, b, add(a, b)); put("sub", a, b, sub(a, b)); put("mul", a, b, mul(a, b)); put("sqr", a, a, sqr(a));
        double c = rnd() * 100;
        put("scale", a, pt(c), scale(a, c));
        I bp = lo(b) > 0 ? b : I{-std::fabs(b.hi) - 1e-3, std::fabs(b.hi) + std::fabs(lo(b)) + 2e-3};
        if (lo(bp) > 0) put("divpos", a, bp, divpos(a, bp));
        if (lo(b) > 0 || b.hi < 0) put("inv", b, b, inv(b));
        if (a.hi >= 0) {                              // the square-root bounds of the third contractor
            double r_hi = std::sqrt(a.hi), r_lo = lo(a) > 0 ? std::nextafter(std::sqrt(lo(a)), 0.0) : 0.0;
            put("sqrt", a, a, I{-r_lo, r_hi});
        }
        double m = mid(a);
        put("rad", a, pt(m), pt(rad(a, m)));
    }
    put("a", IA, IA, IA); put("b", IB, IB, IB);
    I bp = ONE;
    for (int k = 1; k <= 100; k++) { bp = mul(bp, IB); I d = (k & 1) ? I{bp.hi, bp.nlo} : bp; put("detp", pt(k), pt(k), d); put("detbound", pt(k), pt(k), add(ONE, d)); }
    return 0;
}

int main(int argc, char **argv) {
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "cannot set the rounding mode\n"); return 3; }
    if (argc == 3 && !strcmp(argv[1], "selftest")) {
        volatile double n7 = 7, n5 = 5, n3 = 3, n10 = 10;
        IA = I{(-n7) / n5, n7 / n5}; IB = I{(-n3) / n10, n3 / n10}; ONE = pt(1.0);
        return selftest(atol(argv[2]));
    }
    if (argc < 7) { fprintf(stderr, "usage: p1 AN AD BN BD PMIN PMAX [POINTS|- [SLICE NSLICES [CERT|- [LISTS|- [sample|filter|- [K N]]]]]]\n       p1 selftest N\n"); return 2; }
    volatile double one = 1.0, third = 3.0;
    if (one / third == -((-one) / third)) { fprintf(stderr, "the rounding mode is not honoured\n"); return 3; }
    I an, ad, bn, bd;
    if (!enclose_int(argv[1], an) || !enclose_int(argv[2], ad) || !enclose_int(argv[3], bn) || !enclose_int(argv[4], bd)) {
        fprintf(stderr, "a = AN/AD, b = BN/BD with positive integers of at most 38 digits\n"); return 2;
    }
    IA = divpos(an, ad); IB = divpos(bn, bd); ONE = pt(1.0);
    QAN = argv[1]; QAD = argv[2]; QBN = argv[3]; QBD = argv[4];
    int pmin = atoi(argv[5]), pmax = atoi(argv[6]);
    points = argc > 7 && strcmp(argv[7], "-") ? fopen(argv[7], "w") : nullptr;
    int slice = argc > 9 ? atoi(argv[8]) : 0, nslices = argc > 9 ? atoi(argv[9]) : 1;
    // R >= ((1+b) + sqrt((1+b)^2 + 4a)) / (2a): every bounded orbit has |x_n| <= R
    I opb = add(ONE, IB);
    double disc = sqr(opb).hi + 4 * IA.hi;
    double Rhi = (opb.hi + std::sqrt(disc)) / (2 * lo(IA));
    IR = I{Rhi, Rhi};
    printf("a in [%.17g, %.17g] b in [%.17g, %.17g] R <= %.17g rigorous whole-square search", lo(IA), IA.hi, lo(IB), IB.hi, Rhi);
    if (nslices > 1) printf(" slice %d of %d", slice, nslices);
    use_sample = argc > 12 && !strcmp(argv[12], "sample");
    if (argc > 14) {
        part_k = atoll(argv[13]); part_n = atoll(argv[14]);
        if (part_n < 1 || part_k < 1 || part_k > part_n || part_n > 1073741824) { fprintf(stderr, "K N with 1 <= K <= N <= 2^30\n"); return 2; }
    }
    use_filter = argc > 12 && !strcmp(argv[12], "filter");     // control: search the whole square, list the same zeros
    if (argc > 10 && strcmp(argv[10], "-")) {
        const char *err = load_cert(argv[10], Rhi);
        if (err) { fprintf(stderr, "%s\n", err); return 2; }
        use_cert = true;
        printf("; zeros with z_0 in the CORE leaves%s of the certificate (%zu nodes, root half-width %.17g)", use_sample ? " of the sample cells" : "", tnodes.size(), trho);
        if (part_n > 0) printf(", part %lld of %lld", part_k, part_n);
    }
    lists = argc > 11 && strcmp(argv[11], "-") ? fopen(argv[11], "w") : nullptr;
    printf("\nperiod found saddles sinks unproved edge outside min_exponent min_abs_trace second max_rel_width max_box_width nodes krawczyk arb cpu_s dropped cut in_empty\n");
    long tot_found = 0, tot_saddle = 0, tot_sink = 0, tot_unp = 0, tot_edge = 0, tot_nodes = 0; clock_t c1 = clock();
    for (P = pmin; P <= pmax; P++) {
        order.clear();
        for (int d = 0; d <= P / 2; d++) { order.push_back(d); if (d && P - d != d) order.push_back(P - d); }
        fold.assign(P, 0);
        for (int i = 0; 2 * i < P; i++) fold[i] = 2 * i;
        for (int i = 0; 2 * i + 1 < P; i++) fold[P - 1 - i] = 2 * i + 1;
        // 1 + (-b)^p
        I bp = ONE; for (int k = 0; k < P; k++) bp = mul(bp, IB);
        detp = (P & 1) ? I{bp.hi, bp.nlo} : bp;
        detbound = add(ONE, detp);
        n_nodes = n_kraw = n_found = n_saddle = n_sink = n_unproved = n_edge = n_outside = n_second = n_arb = n_dropped = n_cut = n_in_empty = 0; min_expo = min_atr = 1e300; max_relw = max_wT = 0;
        inq_buf.assign(P, 1);
        Box X(P, IR); std::vector<int> q(P);
        if (nslices > 1) {                             // slices of x_0 with common faces, computed once so that neighbours agree
            double w = 2 * Rhi / nslices, a0 = -Rhi + slice * w, a1 = slice + 1 == nslices ? Rhi : -Rhi + (slice + 1) * w;
            X[0] = I{-a0, a1};
        }
        for (int k = 0; k < P; k++) q[k] = k;
        clock_t cs = clock();
        dfs(X, X, q, 1e-2);
        printf("%d %ld %ld %ld %ld %ld %ld %s %s %ld %.3g %.3g %ld %ld %ld %.2f %ld %ld %ld\n", P, n_found, n_saddle, n_sink, n_unproved, n_edge, n_outside, down(min_expo < 1e299 ? min_expo : 0.0, "%.4f", 0), down(min_atr < 1e299 ? min_atr : 0.0, "%.8g", 1),
               n_second, max_relw, max_wT, n_nodes, n_kraw, n_arb, (double)(clock() - cs) / CLOCKS_PER_SEC, n_dropped, n_cut, n_in_empty);
        fflush(stdout);
        tot_found += n_found; tot_saddle += n_saddle; tot_sink += n_sink; tot_unp += n_unproved; tot_edge += n_edge; tot_nodes += n_nodes;
    }
    printf("total found %ld saddles %ld sinks %ld unproved %ld edge %ld nodes %ld search_cpu_s %.2f\n", tot_found, tot_saddle, tot_sink, tot_unp, tot_edge, tot_nodes, (double)(clock() - c1) / CLOCKS_PER_SEC);
    if (points) fclose(points);
    if (lists && fclose(lists) != 0) { fprintf(stderr, "cannot write the lists\n"); return 1; }
    return 0;
}
