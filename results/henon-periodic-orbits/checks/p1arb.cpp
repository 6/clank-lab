// Part of P1; included by p1.cpp when it is compiled with -DP1_ARB (needs FLINT 3.4.0).
//
// The Krawczyk step of p1.cpp, same statement, with F(m), E and K evaluated in ball arithmetic
// (Arb, 256 bits) and the exact rational a and b. Doubles fail on a box when the rounding error of
// F(m), multiplied by the inverse Jacobian, is larger than the box; here that error is negligible.
//
// B = m +- r with m the midpoint of X and r_k >= 2 rad X_k, r_k >= the largest width of X.
// C is the midpoint matrix of an enclosure of J(m)^{-1}: an exact matrix, and any matrix will do.
// Every zero in B lies in K = m - C F(m) + E [-r, r] - a C [0, r^2], E = I - C J(m).
// 0: K misses X, no zero in X.  1: K inside B and sum_j (|E_ij| + 2a |C_ij| r_j) r_j < r_i for all i:
// exactly one zero in B, and T (K rounded outward to doubles) contains it.  2: undecided, every zero
// of B lies in T.  3: no result.
// Arb is called in round-to-nearest; the mode is set back to upward on return.
#include <string>
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <flint/fmpq.h>

static int krawczyk_arb(const Box &X, Box &T) {
    const int p = P;
    const slong prec = 256;
    fesetround(FE_TONEAREST);
    int result = 3;
    arb_mat_t J, C, CJ;
    arb_t a, b, t, u, K, lip, e, rr;
    arf_t klo, khi, blo, bhi, xlo, xhi;
    fmpq_t q;
    arb_mat_init(J, p, p); arb_mat_init(C, p, p); arb_mat_init(CJ, p, p);
    arb_init(a); arb_init(b); arb_init(t); arb_init(u); arb_init(K); arb_init(lip); arb_init(e); arb_init(rr);
    arf_init(klo); arf_init(khi); arf_init(blo); arf_init(bhi); arf_init(xlo); arf_init(xhi);
    fmpq_init(q);
    {   // a = QAN/QAD and b = QBN/QBD exactly, from their decimal text
        std::string sa = std::string(QAN) + "/" + QAD, sb = std::string(QBN) + "/" + QBD;
        if (fmpq_set_str(q, sa.c_str(), 10) != 0) { fprintf(stderr, "cannot read a\n"); exit(2); }
        fmpq_canonicalise(q); arb_set_fmpq(a, q, prec);
        if (fmpq_set_str(q, sb.c_str(), 10) != 0) { fprintf(stderr, "cannot read b\n"); exit(2); }
        fmpq_canonicalise(q); arb_set_fmpq(b, q, prec);
    }
    std::vector<double> m(p), r(p);
    double wmax = 0;
    for (int k = 0; k < p; k++) wmax = std::max(wmax, X[k].hi + X[k].nlo);
    for (int k = 0; k < p; k++) {
        double l = -X[k].nlo, h = X[k].hi;
        m[k] = 0.5 * (l + h);
        if (!(m[k] >= l && m[k] <= h)) m[k] = l;
        double rad = std::max(m[k] - l, h - m[k]);
        r[k] = std::max(std::max(2.0000001 * rad, 1.0000001 * wmax), 1e-15);   // > rad X_k whatever the rounding
    }
    arb_ptr Fm = _arb_vec_init(p);
    for (int k = 0; k < p; k++) {
        int km = k ? k - 1 : p - 1, kp = k + 1 == p ? 0 : k + 1;
        // F_k(m) = m_{k+1} + a m_k^2 - b m_{k-1} - 1
        arb_set_d(t, m[k]); arb_mul(t, t, t, prec); arb_mul(t, t, a, prec);
        arb_set_d(u, m[kp]); arb_add(t, t, u, prec);
        arb_set_d(u, m[km]); arb_mul(u, u, b, prec); arb_sub(t, t, u, prec);
        arb_sub_ui(Fm + k, t, 1, prec);
        // row k of J(m): 1 at column k+1, 2a m_k at column k, -b at column k-1 (coincident entries add)
        arb_add_ui(arb_mat_entry(J, k, kp), arb_mat_entry(J, k, kp), 1, prec);
        arb_set_d(t, m[k]); arb_mul(t, t, a, prec); arb_mul_2exp_si(t, t, 1);
        arb_add(arb_mat_entry(J, k, k), arb_mat_entry(J, k, k), t, prec);
        arb_sub(arb_mat_entry(J, k, km), arb_mat_entry(J, k, km), b, prec);
    }
    if (arb_mat_inv(C, J, prec)) {
        for (int i = 0; i < p; i++) for (int j = 0; j < p; j++) mag_zero(arb_radref(arb_mat_entry(C, i, j)));
        arb_mat_mul(CJ, C, J, prec);
        bool inside = true, contr = true, excluded = false;
        T.assign(p, I{0, 0});
        for (int i = 0; i < p && !excluded; i++) {
            arb_set_d(K, m[i]);
            arb_zero(e); arb_zero(lip);
            for (int j = 0; j < p; j++) {
                arb_srcptr c = arb_mat_entry(C, i, j);
                arb_submul(K, c, Fm + j, prec);                       // - C_ij F_j(m)
                // E_ij = delta_ij - (C J)_ij; |E_ij| r_j
                if (i == j) { arb_sub_ui(t, arb_mat_entry(CJ, i, j), 1, prec); } else arb_set(t, arb_mat_entry(CJ, i, j));
                arb_abs(t, t); arb_set_d(rr, r[j]); arb_mul(t, t, rr, prec);
                arb_add(e, e, t, prec); arb_add(lip, lip, t, prec);
                // - a C_ij [0, r_j^2]: the ball with midpoint and radius a C_ij r_j^2 / 2
                arb_mul(u, rr, rr, prec); arb_mul(u, u, a, prec); arb_mul(u, u, c, prec);    // a C_ij r_j^2
                arb_abs(t, u); arb_mul_2exp_si(t, t, 1); arb_add(lip, lip, t, prec);         // 2a |C_ij| r_j^2
                arb_mul_2exp_si(u, u, -1);
                arb_sub(K, K, u, prec); arb_abs(u, u); arb_add_error(K, u);
            }
            arb_add_error(K, e);
            if (!arb_is_finite(K)) { T.clear(); result = 3; goto done; }
            arb_get_interval_arf(klo, khi, K, prec);
            arf_set_d(xlo, -X[i].nlo); arf_set_d(xhi, X[i].hi);
            if (arf_cmp(khi, xlo) < 0 || arf_cmp(klo, xhi) > 0) { excluded = true; break; }
            // B_i = [m_i - r_i, m_i + r_i], computed exactly
            arf_set_d(blo, m[i]); arf_set_d(bhi, r[i]);
            arf_sub(blo, blo, bhi, ARF_PREC_EXACT, ARF_RND_DOWN);
            arf_set_d(xlo, m[i]); arf_add(bhi, xlo, bhi, ARF_PREC_EXACT, ARF_RND_DOWN);
            if (!(arf_cmp(klo, blo) >= 0 && arf_cmp(khi, bhi) <= 0)) inside = false;
            arb_set_d(rr, r[i]);
            if (!arb_lt(lip, rr)) contr = false;
            T[i] = I{-arf_get_d(klo, ARF_RND_FLOOR), arf_get_d(khi, ARF_RND_CEIL)};
        }
        result = excluded ? 0 : ((inside && contr) ? 1 : 2);
    }
done:
    _arb_vec_clear(Fm, p);
    arb_mat_clear(J); arb_mat_clear(C); arb_mat_clear(CJ);
    arb_clear(a); arb_clear(b); arb_clear(t); arb_clear(u); arb_clear(K); arb_clear(lip); arb_clear(e); arb_clear(rr);
    arf_clear(klo); arf_clear(khi); arf_clear(blo); arf_clear(bhi); arf_clear(xlo); arf_clear(xhi);
    fmpq_clear(q);
    fesetround(FE_UPWARD);
    return result;
}
