/*
 * p2.c -- second, separately written program for the periodic orbits
 * of the Henon map.
 * A second checker, written independently of the first (p1.cpp); its specification is the paper's appendices and checks/README.md.
 *
 * Commands
 *   p2 search AN AD BN BD PMIN PMAX OUT whole
 *   p2 search AN AD BN BD PMIN PMAX OUT rect Q1 Q2 Q3 Q4
 *   p2 search AN AD BN BD PMIN PMAX OUT core CERT
 *   p2 search AN AD BN BD PMIN PMAX OUT sample CERT
 *   p2 check CERT
 *   p2 mkcert OUT ...   (test-certificate writer for acceptance test A3)
 *   p2 pointblock ...   (point evaluation of the block condition, A3 helper)
 *
 * Every bound a conclusion rests on is computed with Arb balls (arb_t)
 * or exact rationals (fmpq_t).  Doubles are used only to guide the search
 * (where to split, the approximate inverse C in the Krawczyk operator) and
 * for printing, where every printed bound is rounded outward from a ball.
 *
 * Method of `search` (the method is not fixed by the specification):
 *   branch and bound over p-dimensional boxes X = X_0 x ... x X_{p-1},
 *   starting from [-R,R]^p (fact F1) restricted to the domain D on the
 *   (x_{p-1}, x_0) face.  Each box is contracted with the three local
 *   consequences of F_k = 0 (fact F2: forward, backward, square root) and,
 *   once small, with the Krawczyk operator (fact F4, re-derived in the
 *   README).  Boxes are bisected in their widest coordinate (at 0 first).
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpq.h>
#include <flint/arf.h>
#include <flint/mag.h>
#include <flint/arb.h>
#include <mpfr.h>

#define P2_VERSION "p2 1.4"
#define MAXP 100

static slong PREC = 128;      /* working precision, bits */
static slong PPREC = 64;      /* precision of the F2 rules in propagation */
static slong EPREC = 64;      /* precision for E = I - C J(m) (only magnitudes used) */

/* ------------------------------------------------------------------ */
/* utilities                                                           */

static double cpu_now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static void die2(const char *msg)
{
    fprintf(stderr, "p2: %s\n", msg);
    exit(2);
}

/* strict decimal integer: optional '-', then one or more digits */
static int parse_int_strict(fmpz_t z, const char *s)
{
    const char *t = s;
    if (*t == '-') t++;
    if (*t == 0) return 0;
    for (const char *u = t; *u; u++)
        if (*u < '0' || *u > '9') return 0;
    return fmpz_set_str(z, s, 10) == 0;
}

/* rational "N/D" with decimal integers, D > 0 */
static int parse_rat(fmpq_t q, const char *s)
{
    const char *sl = strchr(s, '/');
    if (!sl) return 0;
    char buf[512];
    size_t n = (size_t)(sl - s);
    if (n == 0 || n >= sizeof buf) return 0;
    memcpy(buf, s, n);
    buf[n] = 0;
    fmpz_t a, b;
    fmpz_init(a); fmpz_init(b);
    int ok = parse_int_strict(a, buf) && parse_int_strict(b, sl + 1) && fmpz_sgn(b) > 0;
    if (ok) { fmpz_set(fmpq_numref(q), a); fmpz_set(fmpq_denref(q), b); fmpq_canonicalise(q); }
    fmpz_clear(a); fmpz_clear(b);
    return ok;
}

/* ------------------------------------------------------------------ */
/* parameters                                                          */

static fmpq_t Aq, Bq;
static arb_t Ab, Bb, invA, invB, twoA, Rb;
static arf_t Rup, Rneg;        /* Rup >= R; Rneg = -Rup */
static double Ad, Bd;          /* doubles: guidance only */
static mag_t Amag, twoAmag;    /* upper bounds of a and 2a */

static void params_init(void)
{
    fmpq_init(Aq); fmpq_init(Bq);
    arb_init(Ab); arb_init(Bb); arb_init(invA); arb_init(invB); arb_init(twoA); arb_init(Rb);
    arf_init(Rup); arf_init(Rneg);
    mag_init(Amag); mag_init(twoAmag);
}

/* a, b must satisfy a > 0, 0 < b < 1 */
static void prop_fx_setup(void);
static void params_set(const fmpq_t a, const fmpq_t b)
{
    fmpq_set(Aq, a); fmpq_set(Bq, b);
    arb_set_fmpq(Ab, Aq, PREC);
    arb_set_fmpq(Bb, Bq, PREC);
    arb_inv(invA, Ab, PREC);
    arb_inv(invB, Bb, PREC);
    arb_mul_2exp_si(twoA, Ab, 1);
    /* R = ((1+b) + sqrt((1+b)^2 + 4a)) / (2a) */
    arb_t t, s;
    arb_init(t); arb_init(s);
    arb_add_ui(t, Bb, 1, PREC);
    arb_sqr(s, t, PREC);
    arb_mul_2exp_si(Rb, Ab, 2);
    arb_add(s, s, Rb, PREC);
    arb_sqrt(s, s, PREC);
    arb_add(s, s, t, PREC);
    arb_div(Rb, s, twoA, PREC);
    arb_get_ubound_arf(Rup, Rb, PREC);
    arf_neg(Rneg, Rup);
    arb_clear(t); arb_clear(s);
    Ad = fmpq_get_d(Aq);
    Bd = fmpq_get_d(Bq);
    arb_get_mag(Amag, Ab);
    arb_get_mag(twoAmag, twoA);
    prop_fx_setup();
}

static int params_valid(const fmpq_t a, const fmpq_t b)
{
    fmpq_t one;
    fmpq_init(one);
    fmpq_one(one);
    int ok = fmpq_sgn(a) > 0 && fmpq_sgn(b) > 0 && fmpq_cmp(b, one) < 0;
    fmpq_clear(one);
    return ok;
}

/* ------------------------------------------------------------------ */
/* scratch balls                                                       */

static arb_t T1, T2, T3, T4;
static arf_t F1, F2, F3, F4;

static void scratch_init(void)
{
    arb_init(T1); arb_init(T2); arb_init(T3); arb_init(T4);
    arf_init(F1); arf_init(F2); arf_init(F3); arf_init(F4);
}

/* res = lower / upper bound of x^2 for an exact x, via a ball */
static void lb_sq(arf_t res, const arf_t x)
{
    arb_set_arf(T4, x);
    arb_sqr(T4, T4, PPREC);
    arb_get_lbound_arf(res, T4, PPREC);
}
static void ub_sq(arf_t res, const arf_t x)
{
    arb_set_arf(T4, x);
    arb_sqr(T4, T4, PPREC);
    arb_get_ubound_arf(res, T4, PPREC);
}

/* [slo, shi] contains { x^2 : lo <= x <= hi } */
static void sq_bounds(arf_t slo, arf_t shi, const arf_t lo, const arf_t hi)
{
    if (arf_sgn(lo) >= 0) { lb_sq(slo, lo); ub_sq(shi, hi); }
    else if (arf_sgn(hi) <= 0) { lb_sq(slo, hi); ub_sq(shi, lo); }
    else {
        arf_zero(slo);
        if (arf_cmpabs(lo, hi) >= 0) ub_sq(shi, lo); else ub_sq(shi, hi);
    }
}

/* ------------------------------------------------------------------ */
/* boxes: p intervals [lo_k, hi_k] with exact arf endpoints            */

typedef struct {
    int p;
    arf_struct *lo, *hi;
} box_struct;
typedef box_struct box_t[1];

static void box_init(box_t X, int p)
{
    X->p = p;
    X->lo = flint_malloc(sizeof(arf_struct) * p);
    X->hi = flint_malloc(sizeof(arf_struct) * p);
    for (int k = 0; k < p; k++) { arf_init(X->lo + k); arf_init(X->hi + k); }
}
static void box_clear(box_t X)
{
    for (int k = 0; k < X->p; k++) { arf_clear(X->lo + k); arf_clear(X->hi + k); }
    flint_free(X->lo); flint_free(X->hi);
}
static void box_set(box_t Y, const box_t X)
{
    for (int k = 0; k < X->p; k++) { arf_set(Y->lo + k, X->lo + k); arf_set(Y->hi + k, X->hi + k); }
}

/* intersect [lo,hi] with [nlo,nhi]; return 0 if empty */
static int isect(arf_t lo, arf_t hi, const arf_t nlo, const arf_t nhi)
{
    if (arf_cmp(nlo, lo) > 0) arf_set(lo, nlo);
    if (arf_cmp(nhi, hi) < 0) arf_set(hi, nhi);
    return arf_cmp(lo, hi) <= 0;
}

/* width for guidance only (which coordinate to split, when to stop):
   the endpoints rounded outward to doubles, then subtracted */
static double width_d(const arf_t lo, const arf_t hi)
{
    return arf_get_d(hi, ARF_RND_CEIL) - arf_get_d(lo, ARF_RND_FLOOR);
}

static double box_maxw(const box_t X, int *arg)
{
    double w = -1;
    int kk = 0;
    for (int k = 0; k < X->p; k++) {
        double v = width_d(X->lo + k, X->hi + k);
        if (v > w) { w = v; kk = k; }
    }
    if (arg) *arg = kk;
    return w;
}

/* One application of the three consequences of F_k(x) = 0 (fact F2) for
   index k.  Every interval stays a superset of the values of every zero
   in the box, so the order of updates does not matter.  Returns 0 when
   some interval becomes empty. */
static arf_t Pslo, Pshi, Pnlo, Pnhi, Pr0, Pr1, Pa, Pb;

enum { PR_FWD = 1, PR_BWD = 2, PR_SQ = 4 };

static int prop_k(box_t X, int k, int rules)
{
    int p = X->p;
    int km = (k + p - 1) % p, kp = (k + 1) % p;
    arf_struct *lo = X->lo, *hi = X->hi;

    if (rules & PR_FWD) {
    /* forward: x_{k+1} in 1 - a X_k^2 + b X_{k-1} */
    sq_bounds(Pslo, Pshi, lo + k, hi + k);
    arb_mul_arf(T1, Ab, Pshi, PPREC);
    arb_mul_arf(T2, Bb, lo + km, PPREC);
    arb_sub(T2, T2, T1, PPREC);
    arb_add_ui(T2, T2, 1, PPREC);
    arb_get_lbound_arf(Pnlo, T2, PPREC);
    arb_mul_arf(T1, Ab, Pslo, PPREC);
    arb_mul_arf(T2, Bb, hi + km, PPREC);
    arb_sub(T2, T2, T1, PPREC);
    arb_add_ui(T2, T2, 1, PPREC);
    arb_get_ubound_arf(Pnhi, T2, PPREC);
    if (!isect(lo + kp, hi + kp, Pnlo, Pnhi)) return 0;
    }

    if (rules & PR_BWD) {
    /* backward: x_{k-1} in (X_{k+1} - 1 + a X_k^2) / b */
    sq_bounds(Pslo, Pshi, lo + k, hi + k);
    arb_mul_arf(T1, Ab, Pslo, PPREC);
    arb_add_arf(T1, T1, lo + kp, PPREC);
    arb_sub_ui(T1, T1, 1, PPREC);
    arb_mul(T1, T1, invB, PPREC);
    arb_get_lbound_arf(Pnlo, T1, PPREC);
    arb_mul_arf(T1, Ab, Pshi, PPREC);
    arb_add_arf(T1, T1, hi + kp, PPREC);
    arb_sub_ui(T1, T1, 1, PPREC);
    arb_mul(T1, T1, invB, PPREC);
    arb_get_ubound_arf(Pnhi, T1, PPREC);
    if (!isect(lo + km, hi + km, Pnlo, Pnhi)) return 0;
    }

    if (!(rules & PR_SQ)) return 1;
    /* square root: x_k^2 in (1 - X_{k+1} + b X_{k-1}) / a */
    arb_mul_arf(T1, Bb, lo + km, PPREC);
    arb_sub_arf(T1, T1, hi + kp, PPREC);
    arb_add_ui(T1, T1, 1, PPREC);
    arb_mul(T1, T1, invA, PPREC);
    arb_get_lbound_arf(Pslo, T1, PPREC);
    arb_mul_arf(T1, Bb, hi + km, PPREC);
    arb_sub_arf(T1, T1, lo + kp, PPREC);
    arb_add_ui(T1, T1, 1, PPREC);
    arb_mul(T1, T1, invA, PPREC);
    arb_get_ubound_arf(Pshi, T1, PPREC);
    if (arf_sgn(Pshi) < 0) return 0;
    arb_set_arf(T1, Pshi);
    arb_sqrt(T1, T1, PPREC);
    arb_get_ubound_arf(Pr1, T1, PPREC);
    if (arf_sgn(Pslo) > 0) {
        arb_set_arf(T1, Pslo);
        arb_sqrt(T1, T1, PPREC);
        arb_get_lbound_arf(Pr0, T1, PPREC);
        if (arf_sgn(Pr0) < 0) arf_zero(Pr0);
    } else
        arf_zero(Pr0);
    /* X_k intersected with [-r1,-r0] u [r0,r1], then the hull */
    int hasneg, haspos;
    /* negative part: [max(lo,-r1), min(hi,-r0)] */
    arf_neg(Pa, Pr1); if (arf_cmp(lo + k, Pa) > 0) arf_set(Pa, lo + k);
    arf_neg(Pb, Pr0); if (arf_cmp(hi + k, Pb) < 0) arf_set(Pb, hi + k);
    hasneg = arf_cmp(Pa, Pb) <= 0;
    /* positive part: [max(lo,r0), min(hi,r1)] */
    arf_set(Pnlo, Pr0); if (arf_cmp(lo + k, Pnlo) > 0) arf_set(Pnlo, lo + k);
    arf_set(Pnhi, Pr1); if (arf_cmp(hi + k, Pnhi) < 0) arf_set(Pnhi, hi + k);
    haspos = arf_cmp(Pnlo, Pnhi) <= 0;
    if (!hasneg && !haspos) return 0;
    if (hasneg && haspos) { arf_set(lo + k, Pa); arf_set(hi + k, Pnhi); }
    else if (hasneg) { arf_set(lo + k, Pa); arf_set(hi + k, Pb); }
    else { arf_set(lo + k, Pnlo); arf_set(hi + k, Pnhi); }
    return 1;
}

/* The same three rules in fixed point (addendum 5): a number is an
   integer v standing for v / 2^FXB, an exact dyadic rational.  Each
   product is formed exactly in 128-bit integers and then rounded down
   (lower bounds) or up (upper bounds) to a multiple of 2^-FXB, so every
   interval still contains every value of every zero, as with the ball
   version.  The constants enter as the floor and ceiling of a, b, 1/a, 1/b
   times 2^FXB.  README "Range of the fixed-point rules" shows that with
   1/4 <= a <= 2, 1/4 <= b < 1 and every endpoint |v| <= VMAX no operation
   overflows; outside those parameters, or for a box with an endpoint
   beyond VMAX, the arb rules are used. */
#ifndef __SIZEOF_INT128__
#error "P2 needs a compiler with a 128-bit integer type (__int128)"
#endif
#define FXB 56                                   /* F: fraction bits */
#define FX_VMAX ((int64_t)1 << (FXB + 1))        /* |v| <= VMAX: values in [-2, 2] */
typedef __int128 i128;
static int64_t FA[2], FB[2], FIA[2], FIB[2];
static int FX_OK = 0;      /* 1/4 <= a <= 2 and 1/4 <= b < 1 (the range argument) */
static int PROP_FX = -1;   /* -1: not yet read; 0: P2_PROP=arb asks for the arb rules */

/* floor and ceil of y / 2^FXB, with shifts of nonnegative numbers only */
static inline int64_t fl_shift(i128 y)
{
    if (y >= 0) return (int64_t)(y >> FXB);
    return -(int64_t)((-y + (((i128)1 << FXB) - 1)) >> FXB);
}
static inline int64_t ce_shift(i128 y)
{
    if (y >= 0) return (int64_t)((y + (((i128)1 << FXB) - 1)) >> FXB);
    return -(int64_t)((-y) >> FXB);
}
static inline int64_t fx_mul_dn(int64_t x, int64_t y) { return fl_shift((i128)x * y); }
static inline int64_t fx_mul_up(int64_t x, int64_t y) { return ce_shift((i128)x * y); }
/* c x rounded down / up for every c in [C[0], C[1]], C[0] > 0 */
static inline int64_t fx_cmul_dn(const int64_t *C, int64_t x) { return fx_mul_dn(x >= 0 ? C[0] : C[1], x); }
static inline int64_t fx_cmul_up(const int64_t *C, int64_t x) { return fx_mul_up(x >= 0 ? C[1] : C[0], x); }

/* floor(sqrt(N)) for 0 <= N < 2^126 */
static uint64_t isqrt128(i128 N)
{
    if (N <= 0) return 0;
    uint64_t r = (uint64_t)sqrt((double)N);          /* guess, then one Newton step */
    if (r == 0) r = 1;
    r = (uint64_t)(((i128)r + N / r) >> 1);
    while ((i128)r * r > N) r--;
    while ((i128)(r + 1) * (r + 1) <= N) r++;
    return r;
}
/* sqrt(v / 2^FXB) * 2^FXB = sqrt(v 2^FXB), rounded down / up */
static inline int64_t fx_sqrt_dn(int64_t v) { return (int64_t)isqrt128((i128)v << FXB); }
static inline int64_t fx_sqrt_up(int64_t v)
{
    i128 N = (i128)v << FXB;
    uint64_t r = isqrt128(N);
    if ((i128)r * r < N) r++;
    return (int64_t)r;
}

/* fixed point from an exact rational: floor and ceil of q 2^FXB */
static void fx_from_fmpq(int64_t out[2], const fmpq_t q)
{
    fmpz_t t, u;
    fmpz_init(t); fmpz_init(u);
    fmpz_mul_2exp(t, fmpq_numref(q), FXB);
    /* in range when 1/4 <= q <= 4 (checked by the caller); refuse otherwise */
    fmpz_fdiv_q(u, t, fmpq_denref(q)); out[0] = fmpz_fits_si(u) ? fmpz_get_si(u) : 0;
    fmpz_cdiv_q(u, t, fmpq_denref(q)); out[1] = fmpz_fits_si(u) ? fmpz_get_si(u) : 0;
    if (out[0] <= 0) FX_OK = 0;
    fmpz_clear(t); fmpz_clear(u);
}
static void prop_fx_setup(void)
{
    fmpq_t q;
    fmpq_init(q);
    /* the parameters the overflow argument assumes */
    fmpq_t lo4, two, one;
    fmpq_init(lo4); fmpq_init(two); fmpq_init(one);
    fmpq_set_si(lo4, 1, 4); fmpq_set_si(two, 2, 1); fmpq_set_si(one, 1, 1);
    FX_OK = fmpq_cmp(Aq, lo4) >= 0 && fmpq_cmp(Aq, two) <= 0 &&
            fmpq_cmp(Bq, lo4) >= 0 && fmpq_cmp(Bq, one) < 0;
    fmpq_clear(lo4); fmpq_clear(two); fmpq_clear(one);
    if (!FX_OK) { fmpq_clear(q); return; }   /* the arb rules are used */
    fx_from_fmpq(FA, Aq); fx_from_fmpq(FB, Bq);
    fmpq_inv(q, Aq); fx_from_fmpq(FIA, q);
    fmpq_inv(q, Bq); fx_from_fmpq(FIB, q);
    fmpq_clear(q);
}

static const int64_t FX_ONE = (int64_t)1 << FXB;

/* [s1, s2] contains { x^2 : lo <= x <= hi } */
static inline void fx_sq(int64_t *s1, int64_t *s2, int64_t lo, int64_t hi)
{
    if (lo >= 0) { *s1 = fx_mul_dn(lo, lo); *s2 = fx_mul_up(hi, hi); }
    else if (hi <= 0) { *s1 = fx_mul_dn(hi, hi); *s2 = fx_mul_up(lo, lo); }
    else { *s1 = 0; *s2 = -lo >= hi ? fx_mul_up(lo, lo) : fx_mul_up(hi, hi); }
}
/* intersect [*lo, *hi] with [n1, n2]; 0 if empty */
static inline int fx_isect(int64_t *lo, int64_t *hi, int64_t n1, int64_t n2)
{
    if (n1 > *lo) *lo = n1;
    if (n2 < *hi) *hi = n2;
    return *lo <= *hi;
}
/* the rules on (x_{k-1}, x_k, x_{k+1}) = (u, v, w), each as intervals;
   x_k^2 in [s1, s2] given.  Return 0 when an interval becomes empty. */
static inline int fx_rule_fwd(const int64_t *ul, const int64_t *uh, int64_t s1, int64_t s2, int64_t *wl, int64_t *wh)
{
    /* x_{k+1} in 1 - a X_k^2 + b X_{k-1} */
    return fx_isect(wl, wh, FX_ONE - fx_mul_up(FA[1], s2) + fx_cmul_dn(FB, *ul),
                            FX_ONE - fx_mul_dn(FA[0], s1) + fx_cmul_up(FB, *uh));
}
static inline int fx_rule_bwd(int64_t *ul, int64_t *uh, int64_t s1, int64_t s2, const int64_t *wl, const int64_t *wh)
{
    /* x_{k-1} in (X_{k+1} - 1 + a X_k^2) / b */
    return fx_isect(ul, uh, fx_cmul_dn(FIB, *wl - FX_ONE + fx_mul_dn(FA[0], s1)),
                            fx_cmul_up(FIB, *wh - FX_ONE + fx_mul_up(FA[1], s2)));
}
static inline int fx_rule_sq(const int64_t *ul, const int64_t *uh, int64_t *vl, int64_t *vh, const int64_t *wl, const int64_t *wh)
{
    /* x_k^2 in (1 - X_{k+1} + b X_{k-1}) / a; no real x_k has x_k^2 < 0 */
    int64_t s1 = fx_cmul_dn(FIA, FX_ONE - *wh + fx_cmul_dn(FB, *ul));
    int64_t s2 = fx_cmul_up(FIA, FX_ONE - *wl + fx_cmul_up(FB, *uh));
    if (s2 < 0) return 0;
    int64_t r1 = fx_sqrt_up(s2), r0 = s1 > 0 ? fx_sqrt_dn(s1) : 0;
    int64_t a1 = *vl > -r1 ? *vl : -r1, b1 = *vh < -r0 ? *vh : -r0;   /* negative part */
    int64_t a2 = *vl > r0 ? *vl : r0, b2 = *vh < r1 ? *vh : r1;       /* positive part */
    int hasneg = a1 <= b1, haspos = a2 <= b2;
    if (!hasneg && !haspos) return 0;
    if (hasneg && haspos) { *vl = a1; *vh = b2; }
    else if (hasneg) { *vl = a1; *vh = b1; }
    else { *vl = a2; *vh = b2; }
    return 1;
}

static int prop_k_fx(int64_t *lo, int64_t *hi, int p, int k)
{
    int km = (k + p - 1) % p, kp = (k + 1) % p;
    int64_t s1, s2;
    fx_sq(&s1, &s2, lo[k], hi[k]);
    if (!fx_rule_fwd(lo + km, hi + km, s1, s2, lo + kp, hi + kp)) return 0;
    if (!fx_rule_bwd(lo + km, hi + km, s1, s2, lo + kp, hi + kp)) return 0;
    return fx_rule_sq(lo + km, hi + km, lo + k, hi + k, lo + kp, hi + kp);
}

/* arf <-> fixed point: exact one way, outward rounded the other */
static arf_t FXT;
static int FXT_init = 0;
/* *v = floor (rnd FLOOR) or ceil (rnd CEIL) of x 2^FXB; 0 (refused) when
   x is not finite or |x| > 2, so that |v| <= VMAX */
static int fx_from_arf(int64_t *v, const arf_t x, arf_rnd_t rnd)
{
    if (!FXT_init) { arf_init(FXT); FXT_init = 1; }
    if (!arf_is_finite(x) || arf_cmpabs_2exp_si(x, 1) > 0) return 0;
    arf_mul_2exp_si(FXT, x, FXB);
    *v = arf_get_si(FXT, rnd);
    return 1;
}
static void fx_to_arf(arf_t res, int64_t v)
{
    arf_set_si(res, v);
    arf_mul_2exp_si(res, res, -FXB);
}

static void prop_init(void)
{
    arf_init(Pslo); arf_init(Pshi); arf_init(Pnlo); arf_init(Pnhi);
    arf_init(Pr0); arf_init(Pr1); arf_init(Pa); arf_init(Pb);
}

/* sweeps until the total width stops shrinking by 5%.  Each sweep runs
   the forward rule upwards (k = 0, ..., p-1) and the backward rule
   downwards, with the square-root rule both ways, so that information
   crosses the whole cycle in one sweep in both directions. */
static int TRAV_SKIP = 1;            /* no propagation when the cut changes nothing */
static double TRAV_KTH = 1.0 / 512;   /* Krawczyk in the traversal below this width */
static long ST_prop, ST_sweep, ST_kraw, ST_trav;
static double ST_tprop, ST_tkraw;
static int ST_on = -1;
static long ST_hist[100], ST_leafbb;
static int propagate_inner(box_t X, const int *chg, int nchg);
/* nchg < 0: every constraint is due; else the constraints next to the
   coordinates chg[0..nchg-1], which have just been narrowed */
static int propagate(box_t X, const int *chg, int nchg)
{
    if (ST_on < 0) ST_on = getenv("P2STATS") != NULL;
    if (!ST_on) return propagate_inner(X, chg, nchg);
    double t = cpu_now();
    ST_prop++;
    int r = propagate_inner(X, chg, nchg);
    ST_tprop += cpu_now() - t;
    return r;
}
static double PROP_SHRINK = 0.9;
static long ST_fxrefused = 0;

/* fixed point unless P2_PROP=arb or the parameters fall outside the
   range argument */
static int prop_use_fx(void)
{
    if (PROP_FX < 0) {
        const char *e = getenv("P2_PROP");
        PROP_FX = !(e && strcmp(e, "arb") == 0);
    }
    return PROP_FX && FX_OK;
}
static const char *prop_note(void)
{
    static char buf[160];
    if (prop_use_fx())
        snprintf(buf, sizeof buf, "propagation rules in fixed point v/2^%d, |v| <= 2^%d", FXB, FXB + 1);
    else
        snprintf(buf, sizeof buf, "propagation rules in arb balls at %ld bits", (long)PPREC);
    return buf;
}

/* the work list of propagate_inner in fixed point (the box is converted
   with outward rounding at entry, exactly at exit) */
static int propagate_fx(box_t X, const int *chg, int nchg)
{
    int p = X->p;
    int64_t lo[MAXP], hi[MAXP];
    double w[MAXP];
    int q[MAXP];
    char inq[MAXP];
    for (int k = 0; k < p; k++) {
        if (!fx_from_arf(lo + k, X->lo + k, ARF_RND_FLOOR) || !fx_from_arf(hi + k, X->hi + k, ARF_RND_CEIL))
            return -1;                         /* out of range: the caller uses the arb rules */
        w[k] = (double)(hi[k] - lo[k]);
        inq[k] = 0;
    }
    int head = 0, cnt = 0;
#define PUSH(j) do { int j_ = ((j) % p + p) % p; \
        if (!inq[j_]) { inq[j_] = 1; q[(head + cnt) % p] = j_; cnt++; } } while (0)
    if (nchg < 0) { for (int k = 0; k < p; k++) PUSH(k); }
    else for (int i = 0; i < nchg; i++) { PUSH(chg[i] - 1); PUSH(chg[i]); PUSH(chg[i] + 1); }
    long evals = 0;
    while (cnt > 0 && evals < 60L * p) {
        int k = q[head];
        head = (head + 1) % p; cnt--;
        inq[k] = 0;
        evals++;
        if (!prop_k_fx(lo, hi, p, k)) return 0;
        for (int d = -1; d <= 1; d++) {
            int j = (k + d + p) % p;
            double nw = (double)(hi[j] - lo[j]);
            if (nw < PROP_SHRINK * w[j]) { w[j] = nw; PUSH(j - 1); PUSH(j); PUSH(j + 1); }
        }
    }
#undef PUSH
    if (ST_on) ST_sweep += evals;
    /* write back only what narrowed (the fixed-point bound may be looser
       than an exact endpoint that is not a multiple of 2^-FXB) */
    for (int k = 0; k < p; k++) {
        fx_to_arf(FXT, lo[k]); if (arf_cmp(FXT, X->lo + k) > 0) arf_set(X->lo + k, FXT);
        fx_to_arf(FXT, hi[k]); if (arf_cmp(FXT, X->hi + k) < 0) arf_set(X->hi + k, FXT);
    }
    return 1;
}
static int propagate_inner(box_t X, const int *chg, int nchg)
{
    int p = X->p;
    if (prop_use_fx()) {
        int r = propagate_fx(X, chg, nchg);
        if (r >= 0) return r;
        if (ST_on) ST_fxrefused++;
    }
    /* work list: constraint k (fact F2 at index k) is due when one of
       x_{k-1}, x_k, x_{k+1} has shrunk to below PROP_SHRINK times its
       width when that constraint was last queued for it */
    double w[MAXP];
    int q[MAXP];
    char inq[MAXP];
    int head = 0, cnt = 0;
    for (int k = 0; k < p; k++) { w[k] = width_d(X->lo + k, X->hi + k); inq[k] = 0; }
#define PUSH(j) do { int j_ = ((j) % p + p) % p; \
        if (!inq[j_]) { inq[j_] = 1; q[(head + cnt) % p] = j_; cnt++; } } while (0)
    if (nchg < 0) { for (int k = 0; k < p; k++) PUSH(k); }
    else for (int i = 0; i < nchg; i++) { PUSH(chg[i] - 1); PUSH(chg[i]); PUSH(chg[i] + 1); }
    long evals = 0;
    while (cnt > 0 && evals < 60L * p) {
        int k = q[head];
        head = (head + 1) % p; cnt--;
        inq[k] = 0;
        evals++;
        if (!prop_k(X, k, PR_FWD | PR_BWD | PR_SQ)) return 0;
        for (int d = -1; d <= 1; d++) {
            int j = (k + d + p) % p;
            double nw = width_d(X->lo + j, X->hi + j);
            if (nw < PROP_SHRINK * w[j]) { w[j] = nw; PUSH(j - 1); PUSH(j); PUSH(j + 1); }
        }
    }
#undef PUSH
    if (ST_on) ST_sweep += evals;
    return 1;
}

/* ------------------------------------------------------------------ */
/* Krawczyk operator (fact F4)                                         */

typedef struct {
    int p;
    double *J, *Cd, *W;
    int *piv;
    arb_ptr Cb;        /* C as exact balls, row-major p x p */
    arb_ptr m, Fm, ctr, tam;
    arf_struct *mid, *rad;
    mag_struct *e, *pos, *neg;
    arf_struct *Klo, *Khi, *Blo, *Bhi;
} kctx_struct;

static kctx_struct KC;
static int KC_p = 0;

static void kctx_setup(int p)
{
    if (KC_p == p) return;
    if (KC_p) {
        flint_free(KC.J); flint_free(KC.Cd); flint_free(KC.W); flint_free(KC.piv);
        _arb_vec_clear(KC.Cb, KC_p * KC_p);
        _arb_vec_clear(KC.m, KC_p); _arb_vec_clear(KC.Fm, KC_p);
        _arb_vec_clear(KC.ctr, KC_p); _arb_vec_clear(KC.tam, KC_p);
        for (int k = 0; k < KC_p; k++) {
            arf_clear(KC.mid + k); arf_clear(KC.rad + k);
            arf_clear(KC.Klo + k); arf_clear(KC.Khi + k);
            arf_clear(KC.Blo + k); arf_clear(KC.Bhi + k);
            mag_clear(KC.e + k); mag_clear(KC.pos + k); mag_clear(KC.neg + k);
        }
        flint_free(KC.mid); flint_free(KC.rad); flint_free(KC.Klo); flint_free(KC.Khi);
        flint_free(KC.Blo); flint_free(KC.Bhi);
        flint_free(KC.e); flint_free(KC.pos); flint_free(KC.neg);
    }
    KC_p = p;
    KC.p = p;
    KC.J = flint_malloc(sizeof(double) * p * p);
    KC.Cd = flint_malloc(sizeof(double) * p * p);
    KC.W = flint_malloc(sizeof(double) * p * p);
    KC.piv = flint_malloc(sizeof(int) * p);
    KC.Cb = _arb_vec_init(p * p);
    KC.m = _arb_vec_init(p); KC.Fm = _arb_vec_init(p);
    KC.ctr = _arb_vec_init(p); KC.tam = _arb_vec_init(p);
    KC.mid = flint_malloc(sizeof(arf_struct) * p);
    KC.rad = flint_malloc(sizeof(arf_struct) * p);
    KC.Klo = flint_malloc(sizeof(arf_struct) * p);
    KC.Khi = flint_malloc(sizeof(arf_struct) * p);
    KC.Blo = flint_malloc(sizeof(arf_struct) * p);
    KC.Bhi = flint_malloc(sizeof(arf_struct) * p);
    KC.e = flint_malloc(sizeof(mag_struct) * p);
    KC.pos = flint_malloc(sizeof(mag_struct) * p);
    KC.neg = flint_malloc(sizeof(mag_struct) * p);
    for (int k = 0; k < p; k++) {
        arf_init(KC.mid + k); arf_init(KC.rad + k);
        arf_init(KC.Klo + k); arf_init(KC.Khi + k);
        arf_init(KC.Blo + k); arf_init(KC.Bhi + k);
        mag_init(KC.e + k); mag_init(KC.pos + k); mag_init(KC.neg + k);
    }
}

/* approximate inverse of J (double, Gauss-Jordan with partial pivoting).
   Guidance only: C may be any real matrix.  Returns 0 if (nearly) singular. */
static int approx_inverse(int p, double *J, double *C, double *W)
{
    memcpy(W, J, sizeof(double) * p * p);
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++) C[i * p + j] = (i == j);
    for (int c = 0; c < p; c++) {
        int best = c;
        double bv = fabs(W[c * p + c]);
        for (int r = c + 1; r < p; r++)
            if (fabs(W[r * p + c]) > bv) { bv = fabs(W[r * p + c]); best = r; }
        if (!(bv > 1e-300)) return 0;
        if (best != c)
            for (int j = 0; j < p; j++) {
                double t = W[c * p + j]; W[c * p + j] = W[best * p + j]; W[best * p + j] = t;
                t = C[c * p + j]; C[c * p + j] = C[best * p + j]; C[best * p + j] = t;
            }
        double inv = 1.0 / W[c * p + c];
        for (int j = 0; j < p; j++) { W[c * p + j] *= inv; C[c * p + j] *= inv; }
        for (int r = 0; r < p; r++) {
            if (r == c) continue;
            double f = W[r * p + c];
            if (f == 0) continue;
            for (int j = 0; j < p; j++) { W[r * p + j] -= f * W[c * p + j]; C[r * p + j] -= f * C[c * p + j]; }
        }
    }
    for (int i = 0; i < p * p; i++)
        if (!isfinite(C[i])) return 0;
    return 1;
}

enum { K_EMPTY = 0, K_UNIQUE = 1, K_UNDECIDED = 2, K_FAIL = 3 };

/* Krawczyk on B = m +- r, the box X (centre m exact, radius r exact);
   a coordinate of X of radius below 2^(e - PREC/2) (e the exponent of its
   centre, at least 0) is widened to that radius, so B contains X and
   every r_k > 0.
   On return KC.Klo/Khi hold K (when not K_FAIL).
   K_EMPTY: K misses X in some coordinate, so X holds no zero.
   K_UNIQUE: K is inside B and the contraction inequality holds, so B holds
   exactly one zero, and it lies in K intersected with B (KC.Blo, KC.Bhi).
   K_UNDECIDED: every zero of X lies in K intersected with X.            */
static int krawczyk_inner(const box_t X);
static int krawczyk(const box_t X)
{
    if (ST_on != 1) return krawczyk_inner(X);
    double t = cpu_now();
    ST_kraw++;
    int r = krawczyk_inner(X);
    ST_tkraw += cpu_now() - t;
    return r;
}
static int krawczyk_inner(const box_t X)
{
    int p = X->p;
    kctx_setup(p);
    for (int k = 0; k < p; k++) {
        arf_add(KC.mid + k, X->lo + k, X->hi + k, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(KC.mid + k, KC.mid + k, -1);
        arf_sub(KC.rad + k, X->hi + k, X->lo + k, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(KC.rad + k, KC.rad + k, -1);
        if (arf_sgn(KC.rad + k) < 0) return K_FAIL;
        {
            /* a coordinate narrower than about half the working precision is
               widened (epsilon inflation): B contains X, every r_k > 0, and
               K is not swamped by rounding */
            slong e = arf_is_zero(KC.mid + k) ? 0 : fmpz_get_si(ARF_EXPREF(KC.mid + k));
            if (e < 0) e = 0;
            arf_one(F1);
            arf_mul_2exp_si(F1, F1, e - PREC / 2);
            if (arf_cmp(KC.rad + k, F1) < 0) arf_set(KC.rad + k, F1);
        }
        arf_sub(KC.Blo + k, KC.mid + k, KC.rad + k, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_add(KC.Bhi + k, KC.mid + k, KC.rad + k, ARF_PREC_EXACT, ARF_RND_DOWN);
        arb_set_arf(KC.m + k, KC.mid + k);
    }
    /* guidance: double Jacobian at m and its approximate inverse */
    for (int i = 0; i < p * p; i++) KC.J[i] = 0;
    for (int k = 0; k < p; k++) {
        double mk = arf_get_d(KC.mid + k, ARF_RND_NEAR);
        KC.J[k * p + (k + 1) % p] += 1.0;
        KC.J[k * p + k] += 2 * Ad * mk;
        KC.J[k * p + (k + p - 1) % p] += -Bd;
    }
    if (!approx_inverse(p, KC.J, KC.Cd, KC.W)) return K_FAIL;
    for (int i = 0; i < p * p; i++) arb_set_d(KC.Cb + i, KC.Cd[i]);

    /* F(m)_k = m_{k+1} + a m_k^2 - b m_{k-1} - 1 */
    for (int k = 0; k < p; k++) {
        int km = (k + p - 1) % p, kp = (k + 1) % p;
        arb_sqr(T1, KC.m + k, PREC);
        arb_mul(T1, T1, Ab, PREC);
        arb_mul(T2, KC.m + km, Bb, PREC);
        arb_sub(T1, T1, T2, PREC);
        arb_add(T1, T1, KC.m + kp, PREC);
        arb_sub_ui(KC.Fm + k, T1, 1, PREC);
        arb_mul(KC.tam + k, twoA, KC.m + k, EPREC);    /* 2 a m_k */
    }
    mag_t t, u, rj, rj2;
    mag_init(t); mag_init(u); mag_init(rj); mag_init(rj2);
    int all_inside = 1, contract = 1, empty = 0;
    for (int i = 0; i < p; i++) {
        arb_srcptr Ci = KC.Cb + i * p;
        /* ctr_i = m_i - (C F(m))_i */
        arb_dot(KC.ctr + i, KC.m + i, 1, Ci, 1, KC.Fm, 1, p, PREC);
        mag_zero(KC.e + i); mag_zero(KC.pos + i); mag_zero(KC.neg + i);
        for (int j = 0; j < p; j++) {
            int jm = (j + p - 1) % p, jp = (j + 1) % p;
            /* (C J(m))_ij = C_{i,j-1} + 2a m_j C_ij - b C_{i,j+1};  E = I - C J(m) */
            arb_mul(T1, KC.tam + j, Ci + j, EPREC);
            arb_add(T1, T1, Ci + jm, EPREC);
            arb_submul(T1, Bb, Ci + jp, EPREC);
            arb_neg(T1, T1);
            if (i == j) arb_add_ui(T1, T1, 1, EPREC);
            arb_get_mag(t, T1);
            arf_get_mag(rj, KC.rad + j);
            mag_mul(t, t, rj);
            mag_add(KC.e + i, KC.e + i, t);           /* sum |E_ij| r_j */
            mag_mul(rj2, rj, rj);
            double c = KC.Cd[i * p + j];
            if (c != 0) {
                mag_set_d(u, fabs(c));                 /* upper bound of |C_ij| (exact here) */
                mag_mul(u, u, rj2);
                if (c > 0) mag_add(KC.pos + i, KC.pos + i, u);
                else mag_add(KC.neg + i, KC.neg + i, u);
            }
        }
        /* K_i = ctr_i + [-e_i, e_i] - a [sum_{C>0} C r^2, ...]: an interval
           [lb(ctr) - e - a*pos, ub(ctr) + e + a*neg] */
        mag_mul(t, Amag, KC.pos + i);
        mag_add(t, t, KC.e + i);
        arb_set(T2, KC.ctr + i);
        arf_set_mag(F1, t);
        arb_sub_arf(T2, T2, F1, PREC);
        arb_get_lbound_arf(KC.Klo + i, T2, PREC);
        mag_mul(t, Amag, KC.neg + i);
        mag_add(t, t, KC.e + i);
        arb_set(T2, KC.ctr + i);
        arf_set_mag(F1, t);
        arb_add_arf(T2, T2, F1, PREC);
        arb_get_ubound_arf(KC.Khi + i, T2, PREC);
        if (arf_cmp(KC.Klo + i, X->hi + i) > 0 || arf_cmp(KC.Khi + i, X->lo + i) < 0) empty = 1;
        if (arf_cmp(KC.Klo + i, KC.Blo + i) < 0 || arf_cmp(KC.Khi + i, KC.Bhi + i) > 0) all_inside = 0;
        /* contraction: e_i + 2a sum_j |C_ij| r_j^2 < r_i */
        mag_add(t, KC.pos + i, KC.neg + i);
        mag_mul(t, t, twoAmag);
        mag_add(t, t, KC.e + i);
        arf_set_mag(F1, t);
        if (arf_cmp(F1, KC.rad + i) >= 0) contract = 0;
    }
    mag_clear(t); mag_clear(u); mag_clear(rj); mag_clear(rj2);
    if (empty) return K_EMPTY;
    if (all_inside && contract) return K_UNIQUE;
    return K_UNDECIDED;
}

/* ------------------------------------------------------------------ */
/* trace of DH^p over a box                                            */

/* tr ( D_{p-1} ... D_0 ),  D_j = [[t_j, b],[1, 0]],  t_j = -2a x_j,
   over the box with exact endpoints lo, hi (arf) */
static void trace_box_arf(arb_t tr, int p, const arf_struct *lo, const arf_struct *hi)
{
    arb_t m00, m01, m10, m11, t, n0, n1;
    arb_init(m00); arb_init(m01); arb_init(m10); arb_init(m11);
    arb_init(t); arb_init(n0); arb_init(n1);
    arb_one(m00); arb_zero(m01); arb_zero(m10); arb_one(m11);
    for (int j = 0; j < p; j++) {
        arb_set_interval_arf(t, lo + j, hi + j, PREC);
        arb_mul(t, t, twoA, PREC);
        arb_neg(t, t);
        arb_mul(n0, t, m00, PREC); arb_addmul(n0, Bb, m10, PREC);
        arb_mul(n1, t, m01, PREC); arb_addmul(n1, Bb, m11, PREC);
        arb_swap(m10, m00); arb_swap(m11, m01);
        arb_swap(m00, n0); arb_swap(m01, n1);
    }
    arb_add(tr, m00, m11, PREC);
    arb_clear(m00); arb_clear(m01); arb_clear(m10); arb_clear(m11);
    arb_clear(t); arb_clear(n0); arb_clear(n1);
}

static void trace_box_d(arb_t tr, int p, const double *lo, const double *hi)
{
    arb_t m00, m01, m10, m11, t, n0, n1;
    arb_init(m00); arb_init(m01); arb_init(m10); arb_init(m11);
    arb_init(t); arb_init(n0); arb_init(n1);
    arb_one(m00); arb_zero(m01); arb_zero(m10); arb_one(m11);
    for (int j = 0; j < p; j++) {
        arf_set_d(F1, lo[j]); arf_set_d(F2, hi[j]);
        arb_set_interval_arf(t, F1, F2, PREC);
        arb_mul(t, t, twoA, PREC);
        arb_neg(t, t);
        /* [[t,b],[1,0]] * [[m00,m01],[m10,m11]] */
        arb_mul(n0, t, m00, PREC); arb_addmul(n0, Bb, m10, PREC);
        arb_mul(n1, t, m01, PREC); arb_addmul(n1, Bb, m11, PREC);
        arb_swap(m10, m00); arb_swap(m11, m01);
        arb_swap(m00, n0); arb_swap(m01, n1);
    }
    arb_add(tr, m00, m11, PREC);
    arb_clear(m00); arb_clear(m01); arb_clear(m10); arb_clear(m11);
    arb_clear(t); arb_clear(n0); arb_clear(n1);
}

/* ------------------------------------------------------------------ */
/* records                                                             */

enum { KIND_SADDLE = 0, KIND_SINK = 1, KIND_UNDECIDED = 2 };
static const char *kind_name[] = { "SADDLE", "SINK", "UNDECIDED" };

typedef struct {
    double *lo, *hi;     /* p each */
    double trlo, trhi;
    int kind;            /* Z only */
    int dead;
} rec_t;

typedef struct {
    rec_t *v;
    long n, cap;
} recvec;

static void recvec_push(recvec *R, int p, const double *lo, const double *hi, double trlo, double trhi, int kind)
{
    if (R->n == R->cap) {
        R->cap = R->cap ? 2 * R->cap : 1024;
        R->v = realloc(R->v, sizeof(rec_t) * R->cap);
        if (!R->v) die2("out of memory");
    }
    rec_t *r = R->v + R->n++;
    r->lo = malloc(sizeof(double) * p);
    r->hi = malloc(sizeof(double) * p);
    if (!r->lo || !r->hi) die2("out of memory");
    memcpy(r->lo, lo, sizeof(double) * p);
    memcpy(r->hi, hi, sizeof(double) * p);
    r->trlo = trlo; r->trhi = trhi; r->kind = kind; r->dead = 0;
}

static void recvec_free(recvec *R)
{
    for (long i = 0; i < R->n; i++) { free(R->v[i].lo); free(R->v[i].hi); }
    free(R->v);
    R->v = NULL; R->n = R->cap = 0;
}

/* exact threshold 1 + (-b)^p */
static fmpq_t Thr;

/* side: +1 if [lo,hi] > thr, -1 if [lo,hi] < -thr, 0 otherwise;
   inside: 1 if -thr < lo and hi < thr */
static void classify(double trlo, double trhi, int *side, int *inside)
{
    fmpq_t q, nthr;
    fmpq_init(q); fmpq_init(nthr);
    fmpq_neg(nthr, Thr);
    *side = 0; *inside = 0;
    if (isfinite(trlo) && isfinite(trhi)) {
        arf_set_d(F3, trlo); arf_get_fmpq(q, F3);
        int lo_gt_thr = fmpq_cmp(q, Thr) > 0;
        int lo_gt_nthr = fmpq_cmp(q, nthr) > 0;
        arf_set_d(F3, trhi); arf_get_fmpq(q, F3);
        int hi_lt_nthr = fmpq_cmp(q, nthr) < 0;
        int hi_lt_thr = fmpq_cmp(q, Thr) < 0;
        if (lo_gt_thr) *side = 1;
        else if (hi_lt_nthr) *side = -1;
        if (lo_gt_nthr && hi_lt_thr) *inside = 1;
    }
    fmpq_clear(q); fmpq_clear(nthr);
}

static void trace_to_d(const arb_t tr, double *trlo, double *trhi)
{
    if (!arb_is_finite(tr)) { *trlo = -INFINITY; *trhi = INFINITY; }
    else {
        arb_get_lbound_arf(F2, tr, PREC);
        *trlo = arf_get_d(F2, ARF_RND_FLOOR);
        arb_get_ubound_arf(F2, tr, PREC);
        *trhi = arf_get_d(F2, ARF_RND_CEIL);
    }
}

static void trace_bounds_d(int p, const double *lo, const double *hi, double *trlo, double *trhi)
{
    arb_t tr;
    arb_init(tr);
    trace_box_d(tr, p, lo, hi);
    if (!arb_is_finite(tr)) { *trlo = -INFINITY; *trhi = INFINITY; }
    else {
        arb_get_lbound_arf(F2, tr, PREC);
        *trlo = arf_get_d(F2, ARF_RND_FLOOR);
        arb_get_ubound_arf(F2, tr, PREC);
        *trhi = arf_get_d(F2, ARF_RND_CEIL);
    }
    arb_clear(tr);
}

/* ------------------------------------------------------------------ */
/* the search                                                          */

typedef struct {
    int p;
    recvec Z, T, U;
    long nodes;
    int maxdepth;
} search_state;

static search_state SS;

/* domain filter on a printed (x_{p-1}, x_0) face: returns 1 if the face
   may meet D (always sound to return 1) and 0 only if it certainly
   misses D */
static int (*face_meets_D)(int p, const double *lo, const double *hi) = NULL;

/* one box per depth, each allocated on its own so that its address stays
   fixed while the table of pointers grows (P2 1.2 kept the boxes in the
   table itself, so a growth past depth 64 moved them under their users) */
static box_struct **pool = NULL;
static int pool_n = 0;

static box_struct *pool_get(int depth, int p)
{
    if (depth >= pool_n) {
        int nn = depth + 64;
        box_struct **np = realloc(pool, sizeof(box_struct *) * nn);
        if (!np) die2("out of memory");
        pool = np;
        for (int i = pool_n; i < nn; i++) {
            pool[i] = malloc(sizeof(box_struct));
            if (!pool[i]) die2("out of memory");
            box_init(pool[i], p);
        }
        pool_n = nn;
    }
    return pool[depth];
}

static void pool_reset(void)
{
    for (int i = 0; i < pool_n; i++) { box_clear(pool[i]); free(pool[i]); }
    free(pool);
    pool = NULL; pool_n = 0;
}

/* doubles: lower bounds rounded down, upper bounds rounded up */
static void box_to_d(const box_t X, double *lo, double *hi)
{
    for (int k = 0; k < X->p; k++) {
        lo[k] = arf_get_d(X->lo + k, ARF_RND_FLOOR);
        hi[k] = arf_get_d(X->hi + k, ARF_RND_CEIL);
    }
}

static void box_from_d(box_t X, const double *lo, const double *hi)
{
    for (int k = 0; k < X->p; k++) { arf_set_d(X->lo + k, lo[k]); arf_set_d(X->hi + k, hi[k]); }
}

/* emit a T or U line for a box the search gives up on */
static void give_up(const box_t X)
{
    int p = X->p;
    double lo[MAXP], hi[MAXP], trlo, trhi;
    box_to_d(X, lo, hi);
    if (face_meets_D && !face_meets_D(p, lo, hi)) return;
    trace_bounds_d(p, lo, hi, &trlo, &trhi);
    int side, inside;
    classify(trlo, trhi, &side, &inside);
    if (side != 0) recvec_push(&SS.T, p, lo, hi, trlo, trhi, 0);
    else recvec_push(&SS.U, p, lo, hi, 0, 0, 0);
}

/* A unique zero is known to lie in the box W (already contracted).
   Tighten it, then find a double box around it on which uniqueness is
   proved again, compute the trace there and record a Z line.  Returns 0
   if uniqueness on a printable box could not be proved (caller then
   records the tight box as T or U). */
static int finish_zero(box_t W)
{
    int p = W->p;
    /* tighten with Krawczyk iterations */
    for (int it = 0; it < 40; it++) {
        double w0 = box_maxw(W, NULL);
        int r = krawczyk(W);
        if (r == K_FAIL || r == K_EMPTY) break;   /* K_EMPTY impossible here; stop */
        for (int k = 0; k < p; k++) {
            arf_max(W->lo + k, W->lo + k, KC.Blo + k);   /* B contains W */
            arf_min(W->hi + k, W->hi + k, KC.Bhi + k);
            if (!isect(W->lo + k, W->hi + k, KC.Klo + k, KC.Khi + k)) return 0;
        }
        double w1 = box_maxw(W, NULL);
        if (!(w1 < 0.5 * w0) || w1 < ldexp(1.0, (int)(-PREC + 8))) break;
    }
    double lo[MAXP], hi[MAXP];
    box_t D;
    box_init(D, p);
    int ok = 0;
    double pad = 0;
    for (int attempt = 0; attempt < 12 && !ok; attempt++) {
        for (int k = 0; k < p; k++) {
            double l = arf_get_d(W->lo + k, ARF_RND_FLOOR);
            double h = arf_get_d(W->hi + k, ARF_RND_CEIL);
            l = nextafter(l, -INFINITY);
            h = nextafter(h, INFINITY);
            if (pad > 0) { l = l - pad; h = h + pad; l = nextafter(l, -INFINITY); h = nextafter(h, INFINITY); }
            lo[k] = l; hi[k] = h;
        }
        box_from_d(D, lo, hi);
        if (krawczyk(D) == K_UNIQUE) ok = 1;
        else pad = (pad == 0) ? ldexp(1.0, -50) : pad * 16;
    }
    box_clear(D);
    if (!ok) return 0;
    if (face_meets_D && !face_meets_D(p, lo, hi)) return 1;   /* zero has z_0 outside D */
    /* the trace at the zero, from its tight enclosure W (G2 asks for the
       trace at the zero only; over the printed double box it can vary by
       far more than its size at long periods) */
    double trlo, trhi;
    {
        arb_t tr;
        arb_init(tr);
        trace_box_arf(tr, p, W->lo, W->hi);
        trace_to_d(tr, &trlo, &trhi);
        arb_clear(tr);
    }
    int side, inside;
    classify(trlo, trhi, &side, &inside);
    int kind = side ? KIND_SADDLE : (inside ? KIND_SINK : KIND_UNDECIDED);
    recvec_push(&SS.Z, p, lo, hi, trlo, trhi, kind);
    return 1;
}

static const double KTH = 1.0 / 512;    /* try Krawczyk below this width */
static const double MINW = 1e-28;       /* give up below this width     */
static const int MAXDEPTH = 6000;

/* `core` search from one root box (P2 1.3; 0: the traversal of 1.2) */
static int CORE_ROOT;
static const double AFF_MULTI = 1.0 / 128;   /* further anchors: local minima below this width */
static const double FACE_W = 1.0 / 1048576;  /* split the face first down to this width */
static long ST_aff, ST_affcut;

/* Affine chain contractor.  Anchor: the pair (x_{j-1}, x_j) of X; every
   zero in X has x_{j-1} = c_{j-1} + r_{j-1} e1, x_j = c_j + r_j e2 with
   e1, e2 in [-1, 1] (c exact midpoints, r exact radii rounded up).  Going
   forward, write x_k = c_k + d_k with exact centres c_k; F2 gives exactly
       d_{k+1} = rho_{k+1} - 2a c_k d_k - a d_k^2 + b d_{k-1},
       rho_{k+1} = 1 - a c_k^2 + b c_{k-1} - c_{k+1},
   and backward (x_{k-1} = (x_{k+1} - 1 + a x_k^2)/b)
       d_{k-1} = rho'_{k-1} + (d_{k+1} + 2a c_k d_k + a d_k^2)/b,
       rho'_{k-1} = (c_{k+1} - 1 + a c_k^2)/b - c_{k-1}.
   Keep d_k in g_k e1 + h_k e2 + E_k with g_k, h_k exact and E_k a ball
   holding everything else: the rounding of the linear coefficients times
   [-1, 1], rho, and the square term a d_k^2 in [0, a D_k^2], D_k a bound
   of |d_k| over the zeros (from the affine range cut to X_k).  The range
   c_k + |g_k| [-1,1] + |h_k| [-1,1] + E_k holds x_k for every zero in X;
   X_k is cut to it.  Returns 0 when a cut is empty. */
static arb_t AF_g[2][3], AF_h[2][3], AF_E[2][3], AF_t, AF_u, AF_v, AF_w;
static arf_t AF_c[3], AF_x, AF_y;
static unsigned char AF_mark[MAXP];
static int AF_init = 0;

static void aff_rng(arb_t out, const arf_t c, const arb_t g, const arb_t h, const arb_t E)
{
    /* c + |g| [-1,1] + |h| [-1,1] + E */
    arb_set_arf(out, c);
    arb_add(out, out, E, PPREC);
    mag_t m, t;
    mag_init(m); mag_init(t);
    arb_get_mag(m, g);
    arb_get_mag(t, h);
    mag_add(m, m, t);
    mag_add(arb_radref(out), arb_radref(out), m);
    mag_clear(m); mag_clear(t);
}

/* make g exact: g <- mid(g), E += rad(g) [-1, 1] */
static void aff_exact(arb_t g, arb_t E)
{
    mag_add(arb_radref(E), arb_radref(E), arb_radref(g));
    mag_zero(arb_radref(g));
}

static int aff_dir(box_t X, int j, int dir, int *chg, int *nchg)
{
    int p = X->p;
    /* slots 0, 1: k-1, k (forward) or k+1, k (backward) */
    int k0 = dir > 0 ? j - 1 : j, k1 = dir > 0 ? j : j - 1;
    k0 = (k0 % p + p) % p; k1 = (k1 % p + p) % p;
    arf_struct *L0 = X->lo + k0, *H0 = X->hi + k0, *L1 = X->lo + k1, *H1 = X->hi + k1;
    /* centres and radii */
    arf_add(AF_c[0], L0, H0, ARF_PREC_EXACT, ARF_RND_DOWN); arf_mul_2exp_si(AF_c[0], AF_c[0], -1);
    arf_add(AF_c[1], L1, H1, ARF_PREC_EXACT, ARF_RND_DOWN); arf_mul_2exp_si(AF_c[1], AF_c[1], -1);
    arb_zero(AF_g[0][0]); arb_zero(AF_h[0][0]); arb_zero(AF_E[0][0]);
    arb_zero(AF_g[0][1]); arb_zero(AF_h[0][1]); arb_zero(AF_E[0][1]);
    arf_sub(AF_x, H0, AF_c[0], 30, ARF_RND_UP);
    arb_set_arf(AF_g[0][0], AF_x);
    arf_sub(AF_x, H1, AF_c[1], 30, ARF_RND_UP);
    arb_set_arf(AF_h[0][1], AF_x);
    int cur = 0, km1 = k0, k = k1;
    int stale = 0;
    for (int step = 0; step < p; step++) {
        int kn = ((k + dir) % p + p) % p;
        arb_struct *gp = AF_g[0][0], *hp = AF_h[0][0], *Ep = AF_E[0][0];
        arb_struct *gc = AF_g[0][1], *hc = AF_h[0][1], *Ec = AF_E[0][1];
        arb_struct *gn = AF_g[0][2], *hn = AF_h[0][2], *En = AF_E[0][2];
        /* D = bound of |d_k| over the zeros: affine range cut to X_k, minus c_k */
        aff_rng(AF_t, AF_c[1], gc, hc, Ec);
        arb_get_lbound_arf(AF_x, AF_t, PPREC);
        arb_get_ubound_arf(AF_y, AF_t, PPREC);
        if (arf_cmp(AF_x, X->lo + k) < 0) arf_set(AF_x, X->lo + k);
        if (arf_cmp(AF_y, X->hi + k) > 0) arf_set(AF_y, X->hi + k);
        arf_sub(AF_x, AF_x, AF_c[1], PPREC, ARF_RND_UP);
        arf_sub(AF_y, AF_y, AF_c[1], PPREC, ARF_RND_UP);
        arf_abs(AF_x, AF_x); arf_abs(AF_y, AF_y);
        if (arf_cmp(AF_x, AF_y) > 0) arf_swap(AF_x, AF_y);   /* AF_y = D */
        /* quadratic term a d_k^2 in [0, a D^2]: ball aD^2/2 +- aD^2/2 */
        arb_set_arf(AF_u, AF_y);
        arb_sqr(AF_u, AF_u, PPREC);
        arb_mul(AF_u, AF_u, Ab, PPREC);
        arb_mul_2exp_si(AF_u, AF_u, -1);
        arb_add_error(AF_u, AF_u);
        /* new centre (exact) and rho */
        arb_set_arf(AF_v, AF_c[1]);
        arb_sqr(AF_v, AF_v, PPREC);
        arb_mul(AF_v, AF_v, Ab, PPREC);                 /* a c_k^2 */
        arb_set_arf(AF_w, AF_c[0]);
        if (dir > 0) {
            /* c_{k+1} ~ 1 - a c_k^2 + b c_{k-1} */
            arb_mul(AF_w, AF_w, Bb, PPREC);
            arb_sub(AF_w, AF_w, AF_v, PPREC);
            arb_add_ui(AF_w, AF_w, 1, PPREC);
        } else {
            /* c_{k-1} ~ (c_{k+1} - 1 + a c_k^2)/b */
            arb_sub_ui(AF_w, AF_w, 1, PPREC);
            arb_add(AF_w, AF_w, AF_v, PPREC);
            arb_mul(AF_w, AF_w, invB, PPREC);
        }
        arf_set(AF_c[2], arb_midref(AF_w));
        arb_sub_arf(AF_w, AF_w, AF_c[2], PPREC);        /* rho */
        /* linear part: coef = -2a c_k (fwd) or +2a c_k / b (bwd) on slot k;
           b (fwd) or 1/b (bwd) on slot k-1 / k+1 */
        arb_set_arf(AF_v, AF_c[1]);
        arb_mul(AF_v, AF_v, twoA, PPREC);
        if (dir > 0) arb_neg(AF_v, AF_v); else arb_mul(AF_v, AF_v, invB, PPREC);
        const arb_struct *cp = dir > 0 ? Bb : invB;
        arb_mul(gn, AF_v, gc, PPREC); arb_addmul(gn, cp, gp, PPREC);
        arb_mul(hn, AF_v, hc, PPREC); arb_addmul(hn, cp, hp, PPREC);
        arb_mul(En, AF_v, Ec, PPREC); arb_addmul(En, cp, Ep, PPREC);
        arb_add(En, En, AF_w, PPREC);
        if (dir > 0) arb_sub(En, En, AF_u, PPREC);
        else { arb_mul(AF_u, AF_u, invB, PPREC); arb_add(En, En, AF_u, PPREC); }
        aff_exact(gn, En);
        aff_exact(hn, En);
        /* cut X_{kn} */
        aff_rng(AF_t, AF_c[2], gn, hn, En);
        arb_get_lbound_arf(AF_x, AF_t, PPREC);
        arb_get_ubound_arf(AF_y, AF_t, PPREC);
        int hit = 0;
        if (arf_cmp(AF_x, X->lo + kn) > 0) { arf_set(X->lo + kn, AF_x); hit = 1; }
        if (arf_cmp(AF_y, X->hi + kn) < 0) { arf_set(X->hi + kn, AF_y); hit = 1; }
        if (arf_cmp(X->lo + kn, X->hi + kn) > 0) return 0;
        if (hit) {
            ST_affcut++; stale = 0;
            if (!AF_mark[kn]) { AF_mark[kn] = 1; chg[(*nchg)++] = kn; }   /* each coordinate once: nchg <= p */
        }
        else if (++stale >= 3) break;
        /* shift slots */
        arb_swap(gp, gc); arb_swap(hp, hc); arb_swap(Ep, Ec);
        arb_swap(gc, gn); arb_swap(hc, hn); arb_swap(Ec, En);
        arf_swap(AF_c[0], AF_c[1]); arf_swap(AF_c[1], AF_c[2]);
        km1 = k; k = kn;
    }
    (void)km1; (void)cur;
    return 1;
}

static int affine_sweep(box_t X, int *chg, int *nchg)
{
    if (!AF_init) {
        AF_init = 1;
        for (int i = 0; i < 2; i++) for (int t = 0; t < 3; t++) { arb_init(AF_g[i][t]); arb_init(AF_h[i][t]); arb_init(AF_E[i][t]); }
        arb_init(AF_t); arb_init(AF_u); arb_init(AF_v); arb_init(AF_w);
        for (int t = 0; t < 3; t++) arf_init(AF_c[t]);
        arf_init(AF_x); arf_init(AF_y);
    }
    ST_aff++;
    int p = X->p, j = 0;
    double best = INFINITY;
    for (int k = 0; k < p; k++) {
        int km = (k + p - 1) % p;
        double w = fmax(width_d(X->lo + k, X->hi + k), width_d(X->lo + km, X->hi + km));
        if (w < best) { best = w; j = k; }
    }
    *nchg = 0;
    memset(AF_mark, 0, sizeof AF_mark);
    if (!(best < 0.25)) return 1;
    if (!aff_dir(X, j, 1, chg, nchg)) return 0;
    if (!aff_dir(X, j, -1, chg, nchg)) return 0;
    {
        /* further anchors: pairs whose width is a local minimum below AFF_MULTI */
        double w[MAXP];
        for (int k = 0; k < p; k++) w[k] = width_d(X->lo + k, X->hi + k);
        for (int k = 0; k < p; k++) {
            if (k == j) continue;
            int km = (k + p - 1) % p, kp = (k + 1) % p, km2 = (k + p - 2) % p;
            double pw = fmax(w[k], w[km]);
            if (!(pw < AFF_MULTI)) continue;
            if (pw > fmax(w[kp], w[k]) || pw > fmax(w[km], w[km2])) continue;
            if (!aff_dir(X, k, 1, chg, nchg)) return 0;
            if (!aff_dir(X, k, -1, chg, nchg)) return 0;
        }
    }
    return 1;
}
static long ST_hullq, ST_hullv;
static int cu_restrict(box_t X, int *chg, int *nchg);
/* the 1.3 contraction of a node of the `core` search, after its F2
   contraction: the face cut to the hull of the CORE leaves it meets (hull
   = 1; with hull = 0 only the rest, as `contracttest` does for zeros off
   CORE), alternating with F2; then the affine chain contractor and F2 on
   what it narrowed.  0: no zero in X (with z_0 in D when hull = 1). */
static int node_contract(box_t X, int hull)
{
    int chg[4 * MAXP + 4], nchg;
    if (hull)
        for (int it = 0; it < 4; it++) {
            if (!cu_restrict(X, chg, &nchg)) return 0;
            if (!nchg) break;
            if (!propagate(X, chg, nchg)) return 0;
        }
    if (!affine_sweep(X, chg, &nchg)) return 0;
    if (nchg && !propagate(X, chg, nchg)) return 0;
    return 1;
}
static void bb(box_struct *X, int depth, int seed)
{
    SS.nodes++;
    if (depth > SS.maxdepth) SS.maxdepth = depth;
    if (seed != -2 && !propagate(X, &seed, seed < 0 ? -1 : 1)) return;
    if (CORE_ROOT && !node_contract(X, 1)) return;
    int kw;
    double mw = box_maxw(X, &kw);
    if (mw < KTH) {
        for (int it = 0; it < 12; it++) {
            int r = krawczyk(X);
            if (r == K_FAIL) break;
            if (r == K_EMPTY) return;
            if (r == K_UNIQUE) {
                box_t W;
                box_init(W, X->p);
                for (int k = 0; k < X->p; k++) {
                    arf_set(W->lo + k, KC.Blo + k); arf_set(W->hi + k, KC.Bhi + k);
                    isect(W->lo + k, W->hi + k, KC.Klo + k, KC.Khi + k);
                }
                if (!finish_zero(W)) give_up(W);
                box_clear(W);
                return;
            }
            for (int k = 0; k < X->p; k++)
                if (!isect(X->lo + k, X->hi + k, KC.Klo + k, KC.Khi + k)) return;
            double nw = box_maxw(X, &kw);
            if (!(nw < 0.5 * mw)) { mw = nw; break; }
            mw = nw;
        }
    }
    if (mw < MINW || depth >= MAXDEPTH) { give_up(X); return; }
    if (CORE_ROOT) {
        /* the face first, down to FACE_W; then the coordinate before the
           narrow chain that ends at x_{p-1} (the backward frontier) */
        int P = X->p;
        double w0 = width_d(X->lo + 0, X->hi + 0), w1 = width_d(X->lo + P - 1, X->hi + P - 1);
        if (w0 > FACE_W || w1 > FACE_W) kw = w0 >= w1 ? 0 : P - 1;
        else
            for (int k = P - 2; k > 0; k--)
                if (width_d(X->lo + k, X->hi + k) > mw / 4) { kw = k; break; }
    }
    /* bisect coordinate kw: at 0 if it straddles 0, else at the midpoint */
    arf_struct *lo = X->lo + kw, *hi = X->hi + kw;
    if (arf_sgn(lo) < 0 && arf_sgn(hi) > 0) arf_zero(F4);
    else {
        arf_add(F4, lo, hi, PREC, ARF_RND_DOWN);
        arf_mul_2exp_si(F4, F4, -1);
        if (arf_cmp(F4, lo) <= 0 || arf_cmp(F4, hi) >= 0) { give_up(X); return; }
    }
    arf_t cut;
    arf_init(cut);
    arf_set(cut, F4);
    box_struct *Y = pool_get(depth + 1, X->p);
    box_set(Y, X);
    arf_set(Y->hi + kw, cut);
    bb(Y, depth + 1, kw);
    Y = pool_get(depth + 1, X->p);
    box_set(Y, X);
    arf_set(Y->lo + kw, cut);
    bb(Y, depth + 1, kw);
    arf_clear(cut);
}

/* ---- deduplication of Z boxes ---- */

static int P_sort;
static int cmp_rec(const void *A, const void *B)
{
    const rec_t *a = A, *b = B;
    for (int k = 0; k < P_sort; k++) {
        if (a->lo[k] < b->lo[k]) return -1;
        if (a->lo[k] > b->lo[k]) return 1;
    }
    for (int k = 0; k < P_sort; k++) {
        if (a->hi[k] < b->hi[k]) return -1;
        if (a->hi[k] > b->hi[k]) return 1;
    }
    return 0;
}

static int boxes_meet(int p, const rec_t *a, const rec_t *b)
{
    for (int k = 0; k < p; k++)
        if (a->hi[k] < b->lo[k] || b->hi[k] < a->lo[k]) return 0;
    return 1;
}

/* Make Z boxes pairwise disjoint.  Two meeting Z boxes are merged when
   Krawczyk proves uniqueness on their hull (then both hold the same zero).
   Otherwise both become U lines.  Returns the number of merges. */
static long dedupe(int p)
{
    long merges = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        P_sort = p;
        if (SS.Z.n > 1) qsort(SS.Z.v, SS.Z.n, sizeof(rec_t), cmp_rec);   /* never with a null array */
        for (long i = 0; i < SS.Z.n; i++) {
            rec_t *a = SS.Z.v + i;
            if (a->dead) continue;
            for (long j = i + 1; j < SS.Z.n; j++) {
                rec_t *b = SS.Z.v + j;
                if (b->lo[0] > a->hi[0]) break;
                if (b->dead || !boxes_meet(p, a, b)) continue;
                /* hull */
                double lo[MAXP], hi[MAXP];
                for (int k = 0; k < p; k++) {
                    lo[k] = fmin(a->lo[k], b->lo[k]);
                    hi[k] = fmax(a->hi[k], b->hi[k]);
                }
                box_t H;
                box_init(H, p);
                box_from_d(H, lo, hi);
                int r = krawczyk(H);
                box_clear(H);
                if (r == K_UNIQUE) {
                    memcpy(a->lo, lo, sizeof(double) * p);
                    memcpy(a->hi, hi, sizeof(double) * p);
                    /* same zero: both trace intervals contain its trace */
                    double trlo = fmax(a->trlo, b->trlo), trhi = fmin(a->trhi, b->trhi);
                    int side, inside;
                    classify(trlo, trhi, &side, &inside);
                    a->trlo = trlo; a->trhi = trhi;
                    a->kind = side ? KIND_SADDLE : (inside ? KIND_SINK : KIND_UNDECIDED);
                    b->dead = 1;
                    merges++;
                    changed = 1;
                } else {
                    recvec_push(&SS.U, p, a->lo, a->hi, 0, 0, 0);
                    recvec_push(&SS.U, p, b->lo, b->hi, 0, 0, 0);
                    a->dead = b->dead = 1;
                    changed = 1;
                    break;
                }
            }
        }
        /* compact */
        long w = 0;
        for (long i = 0; i < SS.Z.n; i++) {
            if (SS.Z.v[i].dead) { free(SS.Z.v[i].lo); free(SS.Z.v[i].hi); continue; }
            SS.Z.v[w++] = SS.Z.v[i];
        }
        SS.Z.n = w;
    }
    return merges;
}

/* ---- output ---- */

static void print_bounds(FILE *f, int p, const double *lo, const double *hi)
{
    for (int k = 0; k < p; k++) fprintf(f, " %a %a", lo[k], hi[k]);
}

/* lower bound of |trace| for a record whose trace interval is on one side */
static double abs_lb(const rec_t *r)
{
    return r->trlo > 0 ? r->trlo : -r->trhi;
}

static void print_decimal_down(FILE *f, double v)
{
    if (v == 0) { fprintf(f, "0"); return; }
    mpfr_t x;
    mpfr_init2(x, 64);
    mpfr_set_d(x, v, MPFR_RNDD);
    int e10 = (int)floor(log10(fabs(v)));
    int dec = 11 - e10;
    if (dec < 0) dec = 0;
    mpfr_fprintf(f, "%.*RDf", dec, x);
    mpfr_clear(x);
}

/* ------------------------------------------------------------------ */
/* certificate trees                                                   */

enum { NODE_INT = 0, NODE_E = 1, NODE_B = 2, NODE_C = 3 };

typedef struct {
    /* header */
    fmpq_t a, b, g, sigma;
    fmpz_t rn;
    slong rk;
    slong m;
    slong nleaves_hdr;
    /* leaves in depth-first order */
    long nleaves;
    uint8_t *ldepth, *lkind;
    int32_t *lell;          /* leaf i is on line 9 + i */
    /* preorder nodes (built on demand) */
    long nnodes;
    uint8_t *ndepth, *nkind, *ncore;
    uint32_t *nskip;
    int32_t *nleaf;      /* leaf index for leaves, -1 for internal nodes */
    arf_t rho;
} cert_t;

typedef struct {
    long line;
    const char *reason;
} refusal;

static void cert_init(cert_t *C)
{
    memset(C, 0, sizeof *C);
    fmpq_init(C->a); fmpq_init(C->b); fmpq_init(C->g); fmpq_init(C->sigma);
    fmpz_init(C->rn);
    arf_init(C->rho);
}

/* split a line into tokens separated by single spaces; returns count or -1 */
static int tokens(char *s, char **tok, int maxtok)
{
    int n = 0;
    if (*s == 0) return 0;
    char *p = s;
    while (1) {
        if (n == maxtok) return -1;
        if (*p == ' ' || *p == 0) return -1;     /* empty token */
        tok[n++] = p;
        while (*p && *p != ' ') p++;
        if (*p == 0) break;
        *p++ = 0;
    }
    return n;
}

/* next line without its newline; a line holding a NUL byte becomes "\x01"
   (never valid).  Returns -1 at end of file. */
static ssize_t next_line(FILE *f, char **buf, size_t *cap)
{
    ssize_t len = getline(buf, cap, f);
    if (len < 0) return -1;
    if (len > 0 && (*buf)[len - 1] == '\n') (*buf)[--len] = 0;
    if ((ssize_t)strlen(*buf) != len) { (*buf)[0] = '\x01'; (*buf)[1] = 0; len = 1; }
    return len;
}

static int get_q(fmpq_t q, char **tok, int i)
{
    fmpz_t n, d;
    fmpz_init(n); fmpz_init(d);
    int ok = parse_int_strict(n, tok[i]) && parse_int_strict(d, tok[i + 1]) && fmpz_sgn(d) > 0;
    if (ok) { fmpz_set(fmpq_numref(q), n); fmpz_set(fmpq_denref(q), d); fmpq_canonicalise(q); }
    fmpz_clear(n); fmpz_clear(d);
    return ok;
}

static int get_si(slong *v, const char *s, slong lo, slong hi)
{
    fmpz_t z;
    fmpz_init(z);
    int ok = parse_int_strict(z, s) && fmpz_cmp_si(z, lo) >= 0 && fmpz_cmp_si(z, hi) <= 0;
    if (ok) *v = fmpz_get_si(z);
    fmpz_clear(z);
    return ok;
}

/* rho >= R  <=>  a rho^2 - (1+b) rho - 1 >= 0  (rho > 0, exact) */
static int rho_ge_R(const fmpq_t a, const fmpq_t b, const fmpz_t rn, slong rk)
{
    fmpq_t rho, t, u;
    fmpq_init(rho); fmpq_init(t); fmpq_init(u);
    fmpz_set(fmpq_numref(rho), rn);
    fmpz_one(fmpq_denref(rho));
    if (rk >= 0) fmpq_div_2exp(rho, rho, rk); else fmpq_mul_2exp(rho, rho, -rk);
    int ok = fmpq_sgn(rho) > 0;
    fmpq_mul(t, rho, rho);
    fmpq_mul(t, t, a);
    fmpq_one(u);
    fmpq_add(u, u, b);
    fmpq_mul(u, u, rho);
    fmpq_sub(t, t, u);
    fmpq_one(u);
    fmpq_sub(t, t, u);
    ok = ok && fmpq_sgn(t) >= 0;
    fmpq_clear(rho); fmpq_clear(t); fmpq_clear(u);
    return ok;
}

/* Parse a certificate.  Structural refusals are reported in *ref (first
   refused line by line number, among header and structure checks).
   Returns 0 if the file cannot be read. */
static int cert_parse(cert_t *C, const char *path, refusal *ref)
{
    FILE *f = fopen(path, "rb");
    ref->line = 0; ref->reason = NULL;
    if (!f) return 0;
    char *buf = NULL;
    size_t bcap = 0;
    char *tok[8];
    const char *hdr[8] = { "henon-tree", "a", "b", "root", "m", "g", "sigma", "leaves" };
    int want[8] = { 2, 3, 3, 3, 2, 3, 3, 2 };
#define REFUSE(LN, R) do { if (!ref->line) { ref->line = (LN); ref->reason = (R); } goto done; } while (0)
    C->nleaves = 0;
    long cap = 1024;
    C->ldepth = malloc(cap); C->lkind = malloc(cap);
    C->lell = malloc(sizeof(int32_t) * cap);
    for (int h = 0; h < 8; h++) {
        long ln = h + 1;
        if (next_line(f, &buf, &bcap) < 0) REFUSE(ln, "format");
        int n = tokens(buf, tok, 8);
        if (n != want[h] || strcmp(tok[0], hdr[h]) != 0) REFUSE(ln, "format");
        switch (h) {
        case 0: if (strcmp(tok[1], "1") != 0) REFUSE(ln, "format"); break;
        case 1: if (!get_q(C->a, tok, 1) || fmpq_sgn(C->a) <= 0) REFUSE(ln, "format"); break;
        case 2: {
            fmpq_t one; fmpq_init(one); fmpq_one(one);
            int bad = !get_q(C->b, tok, 1) || fmpq_sgn(C->b) <= 0 || fmpq_cmp(C->b, one) >= 0;
            fmpq_clear(one);
            if (bad) REFUSE(ln, "format");
            break; }
        case 3:
            if (!parse_int_strict(C->rn, tok[1]) || !get_si(&C->rk, tok[2], -1000, 1000)) REFUSE(ln, "format");
            if (fmpz_sgn(C->rn) <= 0 || !rho_ge_R(C->a, C->b, C->rn, C->rk)) REFUSE(ln, "root");
            break;
        case 4: if (!get_si(&C->m, tok[1], 1, 100000)) REFUSE(ln, "format"); break;
        case 5: {
            fmpq_t one; fmpq_init(one); fmpq_one(one);
            int bad = !get_q(C->g, tok, 1) || fmpq_cmp(C->g, one) <= 0;
            fmpq_clear(one);
            if (bad) REFUSE(ln, "format");
            break; }
        case 6: {
            fmpq_t one; fmpq_init(one); fmpq_one(one);
            int bad = !get_q(C->sigma, tok, 1) || fmpq_sgn(C->sigma) <= 0 || fmpq_cmp(C->sigma, one) >= 0;
            fmpq_clear(one);
            if (bad) REFUSE(ln, "format");
            break; }
        case 7: if (!get_si(&C->nleaves_hdr, tok[1], 1, WORD(4000000000))) REFUSE(ln, "format"); break;
        }
    }
    arf_set_fmpz(C->rho, C->rn);
    arf_mul_2exp_si(C->rho, C->rho, -C->rk);
    {
        /* leaves (line 9 + index); tiling by the depth stack.  After the
           first refused leaf line the remaining lines are only counted, so
           that a wrong leaf count (line 8, an earlier line) is reported
           first. */
        int stack[200];
        int sp = 0;
        stack[sp++] = 0;
        long ln = 8, count = 0, bad = 0;
        int seen_end = 0;
        const char *badr = NULL;
#define BAD(LN, R) { bad = (LN); badr = (R); continue; }
        while (next_line(f, &buf, &bcap) >= 0) {
            ln++;
            if (strcmp(buf, "end") == 0) { seen_end = 1; break; }
            count++;
            if (bad) continue;
            int n = tokens(buf, tok, 8);
            slong d, ell = 0;
            int kind;
            if (n < 2) BAD(ln, "format");
            if (strcmp(tok[0], "E") == 0 && n == 2) kind = NODE_E;
            else if (strcmp(tok[0], "C") == 0 && n == 2) kind = NODE_C;
            else if (strcmp(tok[0], "B") == 0 && n == 3) kind = NODE_B;
            else BAD(ln, "format");
            if (!get_si(&d, tok[1], 0, 1000000)) BAD(ln, "format");
            if (kind == NODE_B && !get_si(&ell, tok[2], 1, 100000)) BAD(ln, "format");
            if (d > 96) BAD(ln, "tiling");
            if (sp == 0) BAD(ln, "tiling");      /* tree already complete */
            int t = stack[--sp];
            if (d < t) BAD(ln, "tiling");
            for (int k = t + 1; k <= (int)d; k++) stack[sp++] = k;   /* top: deepest pending right child */
            if (C->nleaves == cap) {
                cap *= 2;
                C->ldepth = realloc(C->ldepth, cap); C->lkind = realloc(C->lkind, cap);
                C->lell = realloc(C->lell, sizeof(int32_t) * cap);
                if (!C->ldepth || !C->lkind || !C->lell) die2("out of memory");
            }
            C->ldepth[C->nleaves] = (uint8_t)d;
            C->lkind[C->nleaves] = (uint8_t)kind;
            C->lell[C->nleaves] = (int32_t)ell;
            C->nleaves++;
        }
#undef BAD
        if (count != C->nleaves_hdr) REFUSE(8, "format");
        if (bad) REFUSE(bad, badr);
        if (!seen_end) REFUSE(ln + 1, "format");          /* no end line */
        if (sp != 0) REFUSE(ln, "tiling");                /* incomplete tree: refused at end */
        if (next_line(f, &buf, &bcap) >= 0) REFUSE(ln + 1, "format");   /* text after end */
    }
done:
#undef REFUSE
    free(buf);
    fclose(f);
    return 1;
}

/* preorder node arrays from the leaf depth sequence */
/* CORE leaves outside [CORE_LO, CORE_HI) (leaf indices) do not count as
   CORE for the search domain (optional arguments K N of addendum 2) */
static long CORE_LO = 0, CORE_HI = -1;

static void cert_build_tree(cert_t *C)
{
    long L = C->nleaves;
    long N = 2 * L - 1;
    C->nnodes = N;
    C->ndepth = malloc(N); C->nkind = malloc(N); C->ncore = calloc(N, 1);
    C->nskip = malloc(sizeof(uint32_t) * N);
    C->nleaf = malloc(sizeof(int32_t) * N);
    if (!C->ndepth || !C->nkind || !C->ncore || !C->nskip || !C->nleaf) die2("out of memory");
    long *open = malloc(sizeof(long) * 200);
    int osp = 0;
    long idx = 0;
    int stack[200];
    int sp = 0;
    stack[sp++] = 0;
    for (long li = 0; li < L; li++) {
        int d = C->ldepth[li];
        int t = stack[--sp];
        for (int k = t + 1; k <= d; k++) stack[sp++] = k;
        for (int k = t; k <= d; k++) {
            /* close open nodes of depth >= k */
            while (osp > 0 && C->ndepth[open[osp - 1]] >= k) {
                long c = open[--osp];
                C->nskip[c] = (uint32_t)idx;
                if (C->ncore[c] && osp > 0) C->ncore[open[osp - 1]] = 1;
            }
            C->ndepth[idx] = (uint8_t)k;
            if (k < d) {
                C->nkind[idx] = NODE_INT;
                C->nleaf[idx] = -1;
                open[osp++] = idx;
            } else {
                C->nkind[idx] = C->lkind[li];
                C->nleaf[idx] = (int32_t)li;
                C->nskip[idx] = (uint32_t)(idx + 1);
                if (C->lkind[li] == NODE_C && li >= CORE_LO && (CORE_HI < 0 || li < CORE_HI)) {
                    C->ncore[idx] = 1;
                    if (osp > 0) C->ncore[open[osp - 1]] = 1;
                }
            }
            idx++;
        }
    }
    while (osp > 0) {
        long c = open[--osp];
        C->nskip[c] = (uint32_t)idx;
        if (C->ncore[c] && osp > 0) C->ncore[open[osp - 1]] = 1;
    }
    free(open);
    if (idx != N) die2("internal: tree size");
}

/* node rectangle: x_0 index i0 at level n0 = ceil(d/2), x_{-1} index i1 at
   level n1 = floor(d/2).  Interval of index i at level n:
   rho * [(2i - 2^n), (2i + 2 - 2^n)] / 2^n, exact. */
static void cell_interval(arf_t lo, arf_t hi, const arf_t rho, uint64_t i, int n)
{
    fmpz_t z;
    fmpz_init(z);
    fmpz_set_ui(z, i);
    fmpz_mul_2exp(z, z, 1);
    fmpz_t pw;
    fmpz_init(pw);
    fmpz_one(pw);
    fmpz_mul_2exp(pw, pw, n);
    fmpz_sub(z, z, pw);
    arf_set_fmpz(lo, z);
    arf_mul(lo, lo, rho, ARF_PREC_EXACT, ARF_RND_DOWN);
    arf_mul_2exp_si(lo, lo, -n);
    fmpz_add_ui(z, z, 2);
    arf_set_fmpz(hi, z);
    arf_mul(hi, hi, rho, ARF_PREC_EXACT, ARF_RND_DOWN);
    arf_mul_2exp_si(hi, hi, -n);
    fmpz_clear(z); fmpz_clear(pw);
}

/* ------------------------------------------------------------------ */
/* core / sample domain                                                */

static cert_t *DC = NULL;     /* certificate defining the domain */
static int sample_mode = 0;

static int sample_selected(uint64_t i, uint64_t j)
{
    uint64_t v = ((4099u * i + j) * 2654435761u) & 0xffffffffu;
    return v < (1u << 26);
}

/* does the closed rectangle [xl,xh] x [yl,yh] (x = x_{-1}, y = x_0) meet a
   CORE leaf of DC (for sample: inside a selected depth-24 cell)? exact */
static int rect_meets_core_rec(long node, uint64_t i0, int n0, uint64_t i1, int n1,
                               const arf_t xl, const arf_t xh, const arf_t yl, const arf_t yh)
{
    cert_t *C = DC;
    if (!C->ncore[node]) return 0;
    int d = C->ndepth[node];
    if (sample_mode && d == 24 && !sample_selected(i1, i0)) return 0;
    arf_t lo, hi;
    arf_init(lo); arf_init(hi);
    cell_interval(lo, hi, C->rho, i0, n0);
    int meet = !(arf_cmp(hi, yl) < 0 || arf_cmp(lo, yh) > 0);
    cell_interval(lo, hi, C->rho, i1, n1);
    meet = meet && !(arf_cmp(hi, xl) < 0 || arf_cmp(lo, xh) > 0);
    arf_clear(lo); arf_clear(hi);
    if (!meet) return 0;
    if (C->nkind[node] != NODE_INT) return C->nkind[node] == NODE_C;
    long left = node + 1, right = C->nskip[left];
    if (d % 2 == 0)
        return rect_meets_core_rec(left, 2 * i0, n0 + 1, i1, n1, xl, xh, yl, yh) ||
               rect_meets_core_rec(right, 2 * i0 + 1, n0 + 1, i1, n1, xl, xh, yl, yh);
    else
        return rect_meets_core_rec(left, i0, n0, 2 * i1, n1 + 1, xl, xh, yl, yh) ||
               rect_meets_core_rec(right, i0, n0, 2 * i1 + 1, n1 + 1, xl, xh, yl, yh);
}

static int face_meets_core(int p, const double *lo, const double *hi)
{
    arf_t xl, xh, yl, yh;
    arf_init(xl); arf_init(xh); arf_init(yl); arf_init(yh);
    arf_set_d(xl, lo[p - 1]); arf_set_d(xh, hi[p - 1]);
    arf_set_d(yl, lo[0]); arf_set_d(yh, hi[0]);
    int r = rect_meets_core_rec(0, 0, 0, 0, 0, xl, xh, yl, yh);
    arf_clear(xl); arf_clear(xh); arf_clear(yl); arf_clear(yh);
    return r;
}

/* CORE hull for the root search of `core` (P2 1.3).  Cell bounds in
   integer units u = rho / 2^CU_N (CU_N > every level n0, n1 of the tree):
   index i at level n is [(2i - 2^n) 2^(CU_N-n), (2i + 2 - 2^n) 2^(CU_N-n)] u,
   exact in int64 while CU_N <= 61.  For each internal node with a CORE
   leaf (of the part) below, CQ holds the hull of those leaves as four
   16-bit fractions of the node's cell, lower ends rounded down and upper
   ends up, so the decoded rectangle contains the hull; a leaf's hull is
   its cell.  A query widens the face of a box outward to whole units and
   returns a rectangle containing every point of (face) n (CORE leaves of
   the part); the face may be cut to it. */
static int CU_N = -1;
static arf_t CU_ulo;                           /* rho / 2^CU_N, exactly */
static int64_t CU_X0, CU_X1, CU_Y0, CU_Y1;     /* query rectangle, in units */
static int64_t CU_HX0, CU_HX1, CU_HY0, CU_HY1; /* hull so far; empty if CU_HX0 > CU_HX1 */
static uint16_t (*CQ)[4];

static void cell_units(uint64_t i0, int n0, uint64_t i1, int n1, int64_t *x0, int64_t *sx, int64_t *y0, int64_t *sy)
{
    int64_t s0 = (int64_t)1 << (CU_N - n0), s1 = (int64_t)1 << (CU_N - n1);
    *y0 = ((int64_t)(2 * i0) - ((int64_t)1 << n0)) * s0; *sy = 2 * s0;
    *x0 = ((int64_t)(2 * i1) - ((int64_t)1 << n1)) * s1; *sx = 2 * s1;
}
/* 0 <= v - o <= S, S > 0: fractions of 65535, rounded down / up, and back */
static uint16_t q_dn(int64_t v, int64_t o, int64_t S) { return (uint16_t)(((__int128)(v - o) * 65535) / S); }
static uint16_t q_up(int64_t v, int64_t o, int64_t S) { return (uint16_t)(((__int128)(v - o) * 65535 + S - 1) / S); }
static int64_t dq_dn(uint16_t q, int64_t o, int64_t S) { return o + (int64_t)(((__int128)q * S) / 65535); }
static int64_t dq_up(uint16_t q, int64_t o, int64_t S) { return o + (int64_t)(((__int128)q * S + 65534) / 65535); }

/* exact hull of the CORE leaves below node into B (x0, x1, y0, y1);
   stores the quantised one for internal nodes; 0 if there is none */
static int cq_build(long node, uint64_t i0, int n0, uint64_t i1, int n1, int64_t *B)
{
    cert_t *C = DC;
    if (!C->ncore[node]) return 0;
    int64_t x0, sx, y0, sy;
    cell_units(i0, n0, i1, n1, &x0, &sx, &y0, &sy);
    if (C->nkind[node] != NODE_INT) { B[0] = x0; B[1] = x0 + sx; B[2] = y0; B[3] = y0 + sy; return 1; }
    int d = C->ndepth[node];
    long l = node + 1, r = C->nskip[l];
    int64_t L[4], R[4];
    int hl, hr;
    if (d % 2 == 0) { hl = cq_build(l, 2 * i0, n0 + 1, i1, n1, L); hr = cq_build(r, 2 * i0 + 1, n0 + 1, i1, n1, R); }
    else { hl = cq_build(l, i0, n0, 2 * i1, n1 + 1, L); hr = cq_build(r, i0, n0, 2 * i1 + 1, n1 + 1, R); }
    if (!hl) memcpy(B, R, sizeof L);
    else if (!hr) memcpy(B, L, sizeof L);
    else {
        B[0] = L[0] < R[0] ? L[0] : R[0]; B[1] = L[1] > R[1] ? L[1] : R[1];
        B[2] = L[2] < R[2] ? L[2] : R[2]; B[3] = L[3] > R[3] ? L[3] : R[3];
    }
    uint16_t *q = CQ[node];
    q[0] = q_dn(B[0], x0, sx); q[1] = q_up(B[1], x0, sx);
    q[2] = q_dn(B[2], y0, sy); q[3] = q_up(B[3], y0, sy);
    return 1;
}

/* 0: the root search cannot be used (levels too deep for int64 units) */
static int cu_setup(cert_t *C)
{
    int m = 0;
    for (long i = 0; i < C->nnodes; i++) {
        int n = (C->ndepth[i] + 1) / 2;
        if (n > m) m = n;
    }
    if (m + 1 > 61) return 0;
    CU_N = m + 1;
    arf_init(CU_ulo);
    arf_mul_2exp_si(CU_ulo, C->rho, -CU_N);
    CQ = malloc(sizeof *CQ * C->nnodes);
    if (!CQ) die2("out of memory");
    int64_t B[4];
    cq_build(0, 0, 0, 0, 0, B);
    return 1;
}

/* v / u rounded down (dn = 1) or up, clamped to +-2^62 */
static int64_t cu_units(const arf_t v, int dn)
{
    arf_t t;
    arf_init(t);
    arf_div(t, v, CU_ulo, 80, dn ? ARF_RND_FLOOR : ARF_RND_CEIL);
    fmpz_t z;
    fmpz_init(z);
    arf_get_fmpz(z, t, dn ? ARF_RND_FLOOR : ARF_RND_CEIL);
    int64_t r;
    if (fmpz_cmp_si(z, -(WORD(1) << 62)) < 0) r = -(WORD(1) << 62);
    else if (fmpz_cmp_si(z, WORD(1) << 62) > 0) r = WORD(1) << 62;
    else r = fmpz_get_si(z);
    fmpz_clear(z); arf_clear(t);
    return r;
}

static void cu_add(int64_t xlo, int64_t xhi, int64_t ylo, int64_t yhi)
{
    if (CU_HX0 > CU_HX1) { CU_HX0 = xlo; CU_HX1 = xhi; CU_HY0 = ylo; CU_HY1 = yhi; return; }
    if (xlo < CU_HX0) CU_HX0 = xlo;
    if (xhi > CU_HX1) CU_HX1 = xhi;
    if (ylo < CU_HY0) CU_HY0 = ylo;
    if (yhi > CU_HY1) CU_HY1 = yhi;
}

/* add to the hull every CORE point below node that lies in the query
   rectangle (a containing rectangle of them) */
static void cu_hull(long node, uint64_t i0, int n0, uint64_t i1, int n1)
{
    cert_t *C = DC;
    if (!C->ncore[node]) return;
    ST_hullv++;
    int64_t x0, sx, y0, sy;
    cell_units(i0, n0, i1, n1, &x0, &sx, &y0, &sy);
    int64_t xlo = x0, xhi = x0 + sx, ylo = y0, yhi = y0 + sy;
    int leaf = C->nkind[node] != NODE_INT;
    if (!leaf) {
        const uint16_t *q = CQ[node];
        xlo = dq_dn(q[0], x0, sx); xhi = dq_up(q[1], x0, sx);
        ylo = dq_dn(q[2], y0, sy); yhi = dq_up(q[3], y0, sy);
    }
    int inside = xlo >= CU_X0 && xhi <= CU_X1 && ylo >= CU_Y0 && yhi <= CU_Y1;
    if (ylo < CU_Y0) ylo = CU_Y0;
    if (yhi > CU_Y1) yhi = CU_Y1;
    if (xlo < CU_X0) xlo = CU_X0;
    if (xhi > CU_X1) xhi = CU_X1;
    if (ylo > yhi || xlo > xhi) return;
    if (CU_HX0 <= CU_HX1 && xlo >= CU_HX0 && xhi <= CU_HX1 && ylo >= CU_HY0 && yhi <= CU_HY1) return;
    /* a leaf: its CORE points in the rectangle lie in the cut cell; a node
       whose hull lies inside the rectangle: its CORE points all do */
    if (leaf || inside) { cu_add(xlo, xhi, ylo, yhi); return; }
    int d = C->ndepth[node];
    long l = node + 1, r = C->nskip[l];
    if (d % 2 == 0) { cu_hull(l, 2 * i0, n0 + 1, i1, n1); cu_hull(r, 2 * i0 + 1, n0 + 1, i1, n1); }
    else { cu_hull(l, i0, n0, 2 * i1, n1 + 1); cu_hull(r, i0, n0, 2 * i1 + 1, n1 + 1); }
}

/* cut the face (x_{p-1}, x_0) of X to a rectangle holding its CORE points
   (of the part); 0: it has none.  chg gets the coordinates narrowed. */
static int cu_restrict(box_t X, int *chg, int *nchg)
{
    int p = X->p;
    *nchg = 0;
    ST_hullq++;
    CU_X0 = cu_units(X->lo + (p - 1), 1); CU_X1 = cu_units(X->hi + (p - 1), 0);
    CU_Y0 = cu_units(X->lo + 0, 1); CU_Y1 = cu_units(X->hi + 0, 0);
    CU_HX0 = 1; CU_HX1 = 0;
    cu_hull(0, 0, 0, 0, 0);
    if (CU_HX0 > CU_HX1) return 0;
    arf_t v;
    arf_init(v);
    int ok = 1;
    const int64_t h[2][2] = { { CU_HY0, CU_HY1 }, { CU_HX0, CU_HX1 } };
    for (int c = 0; c < 2 && ok; c++) {
        int k = c ? p - 1 : 0, hit = 0;
        /* h * u is exact */
        arf_mul_si(v, CU_ulo, h[c][0], ARF_PREC_EXACT, ARF_RND_DOWN);
        if (arf_cmp(v, X->lo + k) > 0) { arf_set(X->lo + k, v); hit = 1; }
        arf_mul_si(v, CU_ulo, h[c][1], ARF_PREC_EXACT, ARF_RND_DOWN);
        if (arf_cmp(v, X->hi + k) < 0) { arf_set(X->hi + k, v); hit = 1; }
        if (hit) chg[(*nchg)++] = k;
        ok = arf_cmp(X->lo + k, X->hi + k) <= 0;
    }
    arf_clear(v);
    return ok;
}


static fmpq_t RQ[4];
static int face_meets_rect(int p, const double *lo, const double *hi)
{
    /* face [lo_{p-1},hi_{p-1}] x [lo_0,hi_0] meets [Q1,Q2] x [Q3,Q4] */
    fmpq_t q;
    fmpq_init(q);
    int ok = 1;
    arf_set_d(F3, hi[p - 1]); arf_get_fmpq(q, F3); if (fmpq_cmp(q, RQ[0]) < 0) ok = 0;
    arf_set_d(F3, lo[p - 1]); arf_get_fmpq(q, F3); if (fmpq_cmp(q, RQ[1]) > 0) ok = 0;
    arf_set_d(F3, hi[0]); arf_get_fmpq(q, F3); if (fmpq_cmp(q, RQ[2]) < 0) ok = 0;
    arf_set_d(F3, lo[0]); arf_get_fmpq(q, F3); if (fmpq_cmp(q, RQ[3]) > 0) ok = 0;
    fmpq_clear(q);
    return ok;
}

/* restrict the face of X to the node rectangle and propagate */
static int restrict_face(box_t X, const cert_t *C, uint64_t i0, int n0, uint64_t i1, int n1)
{
    int p = X->p;
    arf_t lo, hi;
    arf_init(lo); arf_init(hi);
    int chg[2], nchg = 0;
    cell_interval(lo, hi, C->rho, i0, n0);
    int ok = 1;
    if (arf_cmp(lo, X->lo + 0) > 0 || arf_cmp(hi, X->hi + 0) < 0) {
        ok = isect(X->lo + 0, X->hi + 0, lo, hi);
        chg[nchg++] = 0;
    }
    cell_interval(lo, hi, C->rho, i1, n1);
    if (ok && (arf_cmp(lo, X->lo + p - 1) > 0 || arf_cmp(hi, X->hi + p - 1) < 0)) {
        ok = isect(X->lo + (p - 1), X->hi + (p - 1), lo, hi);
        chg[nchg++] = p - 1;
    }
    arf_clear(lo); arf_clear(hi);
    if (!ok) return 0;
    if (n0 == 0 && n1 == 0) return propagate(X, NULL, -1);
    /* the box is unchanged: it was propagated before */
    if (nchg == 0 && TRAV_SKIP) return 1;
    return propagate(X, chg, nchg);
}

static void core_trav(long node, uint64_t i0, int n0, uint64_t i1, int n1, box_t X, int depth)
{
    cert_t *C = DC;
    if (!C->ncore[node]) return;
    ST_trav++;
    int d = C->ndepth[node];
    if (sample_mode && d == 24 && !sample_selected(i1, i0)) return;
    if (C->nkind[node] == NODE_C) {
        box_struct *Y = pool_get(depth, X->p);
        box_set(Y, X);
        if (ST_on) ST_leafbb++;
        bb(Y, depth, -2);   /* restrict_face has propagated Y */
        return;
    }
    if (C->nkind[node] != NODE_INT) return;
    if (TRAV_KTH > 0 && box_maxw(X, NULL) < TRAV_KTH) {
        /* Krawczyk on a small box: no zero, or a smaller box (fact F4) */
        int r = krawczyk(X);
        if (r == K_EMPTY) { if (ST_on) ST_hist[d < 100 ? d : 99]++; return; }
        if (r != K_FAIL)
            for (int k = 0; k < X->p; k++)
                if (!isect(X->lo + k, X->hi + k, KC.Klo + k, KC.Khi + k)) return;
    }
    long left = node + 1, right = C->nskip[left];
    for (int s = 0; s < 2; s++) {
        long ch = s ? right : left;
        uint64_t j0 = i0, j1 = i1;
        int m0 = n0, m1 = n1;
        if (d % 2 == 0) { j0 = 2 * i0 + s; m0++; } else { j1 = 2 * i1 + s; m1++; }
        if (!C->ncore[ch]) continue;
        box_t Y;
        box_init(Y, X->p);
        box_set(Y, X);
        if (restrict_face(Y, C, j0, m0, j1, m1))
            core_trav(ch, j0, m0, j1, m1, Y, depth + 1);
        else if (ST_on) ST_hist[d + 1 < 100 ? d + 1 : 99]++;
        box_clear(Y);
    }
}

/* ------------------------------------------------------------------ */
/* search command                                                      */

static char KN_note[160] = "";

static int cmd_search(int argc, char **argv)
{
    /* argv: search AN AD BN BD PMIN PMAX OUT DOMAIN ... */
    if (argc < 9) die2("usage: p2 search AN AD BN BD PMIN PMAX OUT DOMAIN...");
    fmpq_t a, b;
    fmpq_init(a); fmpq_init(b);
    char *tk[4] = { argv[2], argv[3], argv[4], argv[5] };
    if (!get_q(a, tk, 0) || !get_q(b, tk, 2)) die2("bad parameters");
    if (!params_valid(a, b)) die2("need a > 0 and 0 < b < 1");
    slong pmin, pmax;
    if (!get_si(&pmin, argv[6], 1, MAXP) || !get_si(&pmax, argv[7], 1, MAXP) || pmin > pmax) die2("bad periods");
    const char *out = argv[8];
    const char *dom = argc > 9 ? argv[9] : "";
    params_set(a, b);
    cert_t C;
    int mode = 0;     /* 0 whole, 1 rect, 2 core, 3 sample */
    if (strcmp(dom, "whole") == 0 && argc == 10) mode = 0;
    else if (strcmp(dom, "rect") == 0 && argc == 14) {
        mode = 1;
        for (int i = 0; i < 4; i++) { fmpq_init(RQ[i]); if (!parse_rat(RQ[i], argv[10 + i])) die2("bad rect bound"); }
        if (fmpq_cmp(RQ[0], RQ[1]) > 0 || fmpq_cmp(RQ[2], RQ[3]) > 0) die2("empty rect");
        face_meets_D = face_meets_rect;
    } else if ((strcmp(dom, "core") == 0 || strcmp(dom, "sample") == 0) && (argc == 11 || argc == 13)) {
        mode = strcmp(dom, "core") == 0 ? 2 : 3;
        cert_init(&C);
        refusal ref;
        if (!cert_parse(&C, argv[10], &ref)) die2("cannot read certificate");
        if (ref.line) die2("certificate is malformed");
        if (!fmpq_equal(C.a, a) || !fmpq_equal(C.b, b)) die2("certificate parameters differ from the command line");
        if (mode == 3)
            for (long i = 0; i < C.nleaves; i++)
                if (C.lkind[i] == NODE_C && C.ldepth[i] < 24) die2("a CORE leaf has depth below 24");
        if (argc == 13) {
            slong K, N;
            /* addendum 9: N up to 2^30 (addendum 2 had 4096) */
            if (!get_si(&N, argv[12], 1, (slong)1 << 30) || !get_si(&K, argv[11], 1, N)) die2("bad K N");
            /* leaf indices floor((K-1) L / N) <= i < floor(K L / N); the
               products pass 2^53 and, for L < 2^33, stay below 2^63 */
            CORE_LO = (long)(((__int128)(K - 1) * C.nleaves) / N);
            CORE_HI = (long)(((__int128)K * C.nleaves) / N);
            if (CORE_LO < CORE_HI)
                snprintf(KN_note, sizeof KN_note, " part K=%ld of N=%ld (leaf indices %ld..%ld)",
                         (long)K, (long)N, CORE_LO, CORE_HI - 1);
            else   /* N > L: a part may hold no leaf (addendum 9 (2)) */
                snprintf(KN_note, sizeof KN_note, " part K=%ld of N=%ld (leaf indices none, empty part)",
                         (long)K, (long)N);
        }
        cert_build_tree(&C);
        DC = &C;
        if (mode == 2) {
            const char *e = getenv("P2_CORE");
            CORE_ROOT = !(e && strcmp(e, "trav") == 0) && cu_setup(&C);
        }
        sample_mode = (mode == 3);
        face_meets_D = face_meets_core;
    } else die2("bad domain");

    FILE *fo = NULL;
    if (strcmp(out, "-") != 0) {
        fo = fopen(out, "w");
        if (!fo) die2("cannot open OUT");
    }
    printf("# %s, FLINT %s, MPFR %s, precision 128 bits for p <= 32, 4p bits above, %s\n",
           P2_VERSION, flint_version, mpfr_get_version(), prop_note());
    printf("# search a=");
    fmpq_print(a);
    printf(" b=");
    fmpq_print(b);
    printf(" periods %ld..%ld domain %s%s%s\n", (long)pmin, (long)pmax, dom, KN_note,
           mode != 2 ? "" : CORE_ROOT ? "; search from one root box with the CORE hull and the affine chain contractor (1.3)"
                                      : "; search by traversal of the certificate (1.2, P2_CORE=trav)");
    fflush(stdout);

    fmpq_init(Thr);
    for (int p = (int)pmin; p <= (int)pmax; p++) {
        double t0 = cpu_now();
        /* precision grows with the period: traces at long periods are
           sums of large, nearly cancelling products */
        PREC = p <= 32 ? 128 : 4 * p;
        {
            fmpq_t a2, b2;
            fmpq_init(a2); fmpq_init(b2);
            fmpq_set(a2, Aq); fmpq_set(b2, Bq);
            params_set(a2, b2);
            fmpq_clear(a2); fmpq_clear(b2);
        }
        memset(&SS, 0, sizeof SS);
        SS.p = p;
        /* threshold 1 + (-b)^p, exact */
        fmpq_t nb;
        fmpq_init(nb);
        fmpq_neg(nb, Bq);
        fmpq_pow_si(Thr, nb, p);
        fmpq_add_si(Thr, Thr, 1);
        fmpq_clear(nb);

        box_t X;
        box_init(X, p);
        for (int k = 0; k < p; k++) { arf_set(X->lo + k, Rneg); arf_set(X->hi + k, Rup); }
        int nonempty = 1;
        if (mode == 1) {
            /* (x_{p-1}, x_0) in [Q1,Q2] x [Q3,Q4], outward rounded */
            arb_set_fmpq(T1, RQ[0], PREC); arb_get_lbound_arf(F1, T1, PREC);
            arb_set_fmpq(T1, RQ[1], PREC); arb_get_ubound_arf(F2, T1, PREC);
            nonempty = isect(X->lo + (p - 1), X->hi + (p - 1), F1, F2);
            arb_set_fmpq(T1, RQ[2], PREC); arb_get_lbound_arf(F1, T1, PREC);
            arb_set_fmpq(T1, RQ[3], PREC); arb_get_ubound_arf(F2, T1, PREC);
            nonempty = nonempty && isect(X->lo + 0, X->hi + 0, F1, F2);
        }
        if (nonempty) {
            if (mode <= 1) {
                box_struct *Y = pool_get(0, p);
                box_set(Y, X);
                bb(Y, 0, -1);
            } else {
                /* root rectangle [-rho,rho]^2; zeros lie in [-R,R]^2 anyway */
                if (CORE_ROOT) {
                    box_struct *Y = pool_get(0, p);
                    box_set(Y, X);
                    bb(Y, 0, -1);
                } else if (restrict_face(X, &C, 0, 0, 0, 0))
                    core_trav(0, 0, 0, 0, 0, X, 0);
            }
        }
        box_clear(X);
        pool_reset();
        dedupe(p);
        /* sort Z for a deterministic order (dedupe left them sorted) */
        long nsad = 0, nsink = 0, nund = 0;
        double minabs = INFINITY;
        for (long i = 0; i < SS.Z.n; i++) {
            rec_t *r = SS.Z.v + i;
            if (r->kind == KIND_SADDLE) { nsad++; if (abs_lb(r) < minabs) minabs = abs_lb(r); }
            else if (r->kind == KIND_SINK) nsink++;
            else nund++;
            if (fo) {
                fprintf(fo, "Z %d %s %a %a", p, kind_name[r->kind], r->trlo, r->trhi);
                print_bounds(fo, p, r->lo, r->hi);
                fputc('\n', fo);
            }
        }
        for (long i = 0; i < SS.T.n; i++) {
            rec_t *r = SS.T.v + i;
            if (abs_lb(r) < minabs) minabs = abs_lb(r);
            if (fo) {
                fprintf(fo, "T %d %a %a", p, r->trlo, r->trhi);
                print_bounds(fo, p, r->lo, r->hi);
                fputc('\n', fo);
            }
        }
        for (long i = 0; i < SS.U.n; i++) {
            rec_t *r = SS.U.v + i;
            if (fo) {
                fprintf(fo, "U %d", p);
                print_bounds(fo, p, r->lo, r->hi);
                fputc('\n', fo);
            }
        }
        if (fo) fflush(fo);
        double cpu = cpu_now() - t0;
        printf("S %d %ld %ld %ld %ld %ld ", p, SS.Z.n, nsad, nsink, SS.T.n, SS.U.n + nund);
        print_decimal_down(stdout, isfinite(minabs) ? minabs : 0);
        printf(" %.3f\n", cpu);
        printf("# p %d nodes %ld maxdepth %d\n", p, SS.nodes, SS.maxdepth);
        if (ST_on == 1) {
            printf("# stats p %d trav %ld prop %ld evals %ld tprop %.2f kraw %ld tkraw %.2f fx_refused %ld\n",
                   p, ST_trav, ST_prop, ST_sweep, ST_tprop, ST_kraw, ST_tkraw, ST_fxrefused);
            ST_fxrefused = 0;
            printf("# stats pruned by depth:");
            for (int i = 0; i < 100; i++) if (ST_hist[i]) printf(" %d:%ld", i, ST_hist[i]);
            printf("; core leaves searched %ld; hull queries %ld visits %ld\n", ST_leafbb, ST_hullq, ST_hullv);
            ST_hullq = ST_hullv = 0;
            printf("# stats affine sweeps %ld cuts %ld\n", ST_aff, ST_affcut);
            ST_aff = ST_affcut = 0;
            memset(ST_hist, 0, sizeof ST_hist); ST_leafbb = 0;
            ST_trav = ST_prop = ST_sweep = ST_kraw = 0; ST_tprop = ST_tkraw = 0;
        }
        fflush(stdout);
        recvec_free(&SS.Z); recvec_free(&SS.T); recvec_free(&SS.U);
    }
    if (fo && fclose(fo) != 0) die2("error writing OUT");
    return 0;
}

/* ------------------------------------------------------------------ */
/* the certificate checker                                             */
/* (evaluation of E and B leaves; written below)                       */

/* ---- affine enclosures of an orbit ----
   x = c + g e1 + h e2 + eps,  e1, e2 in [-1,1],  |eps| <= r,
   where (x_{-1}, x_0) = (c1 + w1 e1, c0 + w0 e2) runs over the box.
   Invariant: there are exact c*, g*, h* in the balls c, g, h and r* <= r
   such that the formula holds for every point of the box.              */

typedef struct { arb_t c, g, h, r; } aff_struct;
typedef aff_struct aff_t[1];

static void aff_init(aff_t x) { arb_init(x->c); arb_init(x->g); arb_init(x->h); arb_init(x->r); }
static void aff_clear(aff_t x) { arb_clear(x->c); arb_clear(x->g); arb_clear(x->h); arb_clear(x->r); }
static void aff_swap(aff_t y, aff_t x) { arb_swap(y->c, x->c); arb_swap(y->g, x->g); arb_swap(y->h, x->h); arb_swap(y->r, x->r); }

static arb_t AS, AQ, AT, AU;
static arf_t AL, AH;

static void aff_scratch_init(void)
{
    arb_init(AS); arb_init(AQ); arb_init(AT); arb_init(AU);
    arf_init(AL); arf_init(AH);
}

/* enclosing interval [lo, hi] */
static void aff_bounds(arf_t lo, arf_t hi, const aff_t x)
{
    arb_get_abs_ubound_arf(AL, x->g, PREC);
    arb_get_abs_ubound_arf(AH, x->h, PREC);
    arb_set_arf(AS, AL);
    arb_add_arf(AS, AS, AH, PREC);
    arb_get_abs_ubound_arf(AL, x->r, PREC);
    arb_add_arf(AS, AS, AL, PREC);             /* s = |g| + |h| + r (upper) */
    arb_sub(AT, x->c, AS, PREC);
    arb_get_lbound_arf(lo, AT, PREC);
    arb_add(AT, x->c, AS, PREC);
    arb_get_ubound_arf(hi, AT, PREC);
}

/* replace x by the plain interval [lo, hi] */
static void aff_set_interval(aff_t x, const arf_t lo, const arf_t hi)
{
    arb_set_arf(x->c, lo);
    arb_add_arf(x->c, x->c, hi, PREC);
    arb_mul_2exp_si(x->c, x->c, -1);
    arb_set_arf(x->r, hi);
    arb_sub_arf(x->r, x->r, lo, PREC);
    arb_mul_2exp_si(x->r, x->r, -1);
    arb_get_abs_ubound_arf(AL, x->r, PREC);
    arb_set_arf(x->r, AL);                     /* x = c* + eps, c* in c, |eps| <= r */
    arb_zero(x->g); arb_zero(x->h);
}

/* cut x to [-Rup, Rup] (valid for bounded orbits).  Returns 0 if x misses
   [-Rup, Rup], i.e. no bounded orbit passes through the box. */
static int aff_cut(aff_t x, arf_t lo, arf_t hi)
{
    aff_bounds(lo, hi, x);
    if (arf_cmp(lo, Rup) > 0 || arf_cmp(hi, Rneg) < 0) return 0;
    if (arf_cmp(lo, Rneg) < 0 || arf_cmp(hi, Rup) > 0) {
        if (arf_cmp(lo, Rneg) < 0) arf_set(lo, Rneg);
        if (arf_cmp(hi, Rup) > 0) arf_set(hi, Rup);
        aff_set_interval(x, lo, hi);
    }
    return 1;
}

/* q/2 with q = (|g| + |h| + r)^2, and |c| r: helpers */
static void aff_sq_parts(arb_t halfq, arb_t cr, const aff_t x)
{
    arb_get_abs_ubound_arf(AL, x->g, PREC);
    arb_get_abs_ubound_arf(AH, x->h, PREC);
    arb_set_arf(AS, AL);
    arb_add_arf(AS, AS, AH, PREC);
    arb_get_abs_ubound_arf(AL, x->r, PREC);
    arb_add_arf(AS, AS, AL, PREC);
    arb_sqr(halfq, AS, PREC);
    arb_mul_2exp_si(halfq, halfq, -1);
    arb_get_abs_ubound_arf(AH, x->c, PREC);
    arb_set_arf(cr, AH);
    arb_mul_arf(cr, cr, AL, PREC);            /* |c| r (upper) */
}

/* y = 1 - a x^2 + b xm */
static void aff_forward(aff_t y, const aff_t x, const aff_t xm)
{
    aff_sq_parts(AQ, AU, x);
    /* c' = 1 - a (c^2 + q/2) + b c_m */
    arb_sqr(AT, x->c, PREC);
    arb_add(AT, AT, AQ, PREC);
    arb_mul(AT, AT, Ab, PREC);
    arb_mul(y->c, Bb, xm->c, PREC);
    arb_sub(y->c, y->c, AT, PREC);
    arb_add_ui(y->c, y->c, 1, PREC);
    /* g' = -2a c g + b g_m ; h' likewise */
    arb_mul(AT, twoA, x->c, PREC);
    arb_mul(y->g, Bb, xm->g, PREC);
    arb_submul(y->g, AT, x->g, PREC);
    arb_mul(y->h, Bb, xm->h, PREC);
    arb_submul(y->h, AT, x->h, PREC);
    /* r' = a (2|c| r + q/2) + b r_m */
    arb_mul_2exp_si(AU, AU, 1);
    arb_add(AU, AU, AQ, PREC);
    arb_mul(AU, AU, Ab, PREC);
    arb_addmul(AU, Bb, xm->r, PREC);
    arb_get_abs_ubound_arf(AL, AU, PREC);
    arb_set_arf(y->r, AL);
}

/* y = (xp - 1 + a x^2) / b */
static void aff_backward(aff_t y, const aff_t x, const aff_t xp)
{
    aff_sq_parts(AQ, AU, x);
    arb_sqr(AT, x->c, PREC);
    arb_add(AT, AT, AQ, PREC);
    arb_mul(AT, AT, Ab, PREC);
    arb_add(AT, AT, xp->c, PREC);
    arb_sub_ui(AT, AT, 1, PREC);
    arb_mul(y->c, AT, invB, PREC);
    arb_mul(AT, twoA, x->c, PREC);
    arb_set(AS, xp->g);
    arb_addmul(AS, AT, x->g, PREC);
    arb_mul(y->g, AS, invB, PREC);
    arb_set(AS, xp->h);
    arb_addmul(AS, AT, x->h, PREC);
    arb_mul(y->h, AS, invB, PREC);
    arb_mul_2exp_si(AU, AU, 1);
    arb_add(AU, AU, AQ, PREC);
    arb_mul(AU, AU, Ab, PREC);
    arb_add(AU, AU, xp->r, PREC);
    arb_mul(AU, AU, invB, PREC);
    arb_get_abs_ubound_arf(AL, AU, PREC);
    arb_set_arf(y->r, AL);
}

/* start forms for the box [l1,h1] x [l0,h0] of (x_{-1}, x_0) */
static void aff_start(aff_t xm1, aff_t x0, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    arb_set_arf(xm1->c, l1); arb_add_arf(xm1->c, xm1->c, h1, PREC); arb_mul_2exp_si(xm1->c, xm1->c, -1);
    arb_set_arf(xm1->g, h1); arb_sub_arf(xm1->g, xm1->g, l1, PREC); arb_mul_2exp_si(xm1->g, xm1->g, -1);
    arb_zero(xm1->h); arb_zero(xm1->r);
    arb_set_arf(x0->c, l0); arb_add_arf(x0->c, x0->c, h0, PREC); arb_mul_2exp_si(x0->c, x0->c, -1);
    arb_set_arf(x0->h, h0); arb_sub_arf(x0->h, x0->h, l0, PREC); arb_mul_2exp_si(x0->h, x0->h, -1);
    arb_zero(x0->g); arb_zero(x0->r);
}

/* ---- E: no point of the box lies on a bounded orbit ---- */

static const int E_STEPS = 120;

static int full_interval(const arf_t lo, const arf_t hi)
{
    return arf_cmp(lo, Rneg) <= 0 && arf_cmp(hi, Rup) >= 0;
}

static int eval_E(const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    aff_t a0, a1, a2;
    arf_t lo, hi;
    int res = 0;
    aff_init(a0); aff_init(a1); aff_init(a2);
    arf_init(lo); arf_init(hi);
    for (int dir = 0; dir < 2 && !res; dir++) {
        aff_start(a0, a1, l1, h1, l0, h0);       /* a0 = x_{-1}, a1 = x_0 */
        if (!aff_cut(a0, lo, hi) || !aff_cut(a1, lo, hi)) { res = 1; break; }
        if (dir == 1) aff_swap(a0, a1);          /* backward: a0 = x_0 (later), a1 = x_{-1} */
        int fullrun = 0;
        for (int s = 0; s < E_STEPS; s++) {
            if (dir == 0) aff_forward(a2, a1, a0);
            else aff_backward(a2, a1, a0);
            if (!aff_cut(a2, lo, hi)) { res = 1; break; }
            fullrun = full_interval(lo, hi) ? fullrun + 1 : 0;
            if (fullrun >= 2) break;
            aff_swap(a0, a1);
            aff_swap(a1, a2);
        }
    }
    aff_clear(a0); aff_clear(a1); aff_clear(a2);
    arf_clear(lo); arf_clear(hi);
    return res;
}

/* ---- B: the block condition ---- */

typedef struct {
    int m;
    arb_t g, sigma, s1;      /* g, sigma, sqrt(1 - sigma^2) */
} blockpar;

static blockpar BP;

static void blockpar_set(int m, const fmpq_t g, const fmpq_t sigma)
{
    BP.m = m;
    arb_init(BP.g); arb_init(BP.sigma); arb_init(BP.s1);
    arb_set_fmpq(BP.g, g, PREC);
    arb_set_fmpq(BP.sigma, sigma, PREC);
    arb_sqr(BP.s1, BP.sigma, PREC);
    arb_sub_ui(BP.s1, BP.s1, 1, PREC);
    arb_neg(BP.s1, BP.s1);
    arb_sqrt(BP.s1, BP.s1, PREC);
}

/* v <- D_j v for j in [j0, j1), with t_j balls */
static void vec_run(arb_t v0, arb_t v1, arb_srcptr t, int j0, int j1)
{
    arb_t n;
    arb_init(n);
    for (int j = j0; j < j1; j++) {
        arb_mul(n, t + j, v0, PREC);
        arb_addmul(n, Bb, v1, PREC);
        arb_swap(v1, v0);
        arb_swap(v0, n);
    }
    arb_clear(n);
}

/* lower / upper bounds of the Euclidean norm of a ball vector */
static void norm_lb(arf_t res, const arb_t v0, const arb_t v1)
{
    arb_t s, t;
    arb_init(s); arb_init(t);
    arb_get_abs_lbound_arf(F1, v0, PREC);
    arb_set_arf(s, F1);
    arb_sqr(s, s, PREC);
    arb_get_abs_lbound_arf(F1, v1, PREC);
    arb_set_arf(t, F1);
    arb_addmul(s, t, t, PREC);
    arb_sqrt(s, s, PREC);
    arb_get_lbound_arf(res, s, PREC);
    if (arf_sgn(res) < 0 || arf_is_nan(res)) arf_zero(res);
    arb_clear(s); arb_clear(t);
}
static void norm_ub(arf_t res, const arb_t v0, const arb_t v1)
{
    arb_t s, t;
    arb_init(s); arb_init(t);
    arb_get_abs_ubound_arf(F1, v0, PREC);
    arb_set_arf(s, F1);
    arb_sqr(s, s, PREC);
    arb_get_abs_ubound_arf(F1, v1, PREC);
    arb_set_arf(t, F1);
    arb_addmul(s, t, t, PREC);
    arb_sqrt(s, s, PREC);
    arb_get_ubound_arf(res, s, PREC);
    arb_clear(s); arb_clear(t);
}

/* Quantities over a box, for length ell:
   Alo, Ahi: bounds of A;  Nhi: Frobenius upper bound of P;  Nlo: lower
   bound of the spectral norm of P;  Gylo, Gyhi, Gelo, Gehi.
   Returns 0 if the box holds no bounded orbit (some x_j misses [-R,R]). */
typedef struct { arf_t Alo, Ahi, Nhi, Nlo, Gylo, Gyhi, Gelo, Gehi; } bq_t;

static void bq_init(bq_t *q)
{
    arf_init(q->Alo); arf_init(q->Ahi); arf_init(q->Nhi); arf_init(q->Nlo);
    arf_init(q->Gylo); arf_init(q->Gyhi); arf_init(q->Gelo); arf_init(q->Gehi);
}
static void bq_clear(bq_t *q)
{
    arf_clear(q->Alo); arf_clear(q->Ahi); arf_clear(q->Nhi); arf_clear(q->Nlo);
    arf_clear(q->Gylo); arf_clear(q->Gyhi); arf_clear(q->Gelo); arf_clear(q->Gehi);
}

static void ratio_bounds(arf_t lo, arf_t hi, const arf_t nlo, const arf_t nhi, const arf_t dlo, const arf_t dhi)
{
    arb_t s;
    arb_init(s);
    if (arf_sgn(dhi) > 0) {
        arb_set_arf(s, nlo);
        arb_div_arf(s, s, dhi, PREC);
        arb_get_lbound_arf(lo, s, PREC);
        if (arf_sgn(lo) < 0) arf_zero(lo);
    } else arf_zero(lo);
    if (arf_sgn(dlo) > 0) {
        arb_set_arf(s, nhi);
        arb_div_arf(s, s, dlo, PREC);
        arb_get_ubound_arf(hi, s, PREC);
    } else arf_pos_inf(hi);
    arb_clear(s);
}

static int block_quantities(bq_t *q, int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    int m = BP.m, n = m + ell;
    int maxj = n > 1 ? n : 1;
    arb_ptr t = _arb_vec_init(maxj);
    aff_t a0, a1, a2;
    arf_t lo, hi, nlo, nhi, dlo, dhi;
    aff_init(a0); aff_init(a1); aff_init(a2);
    arf_init(lo); arf_init(hi); arf_init(nlo); arf_init(nhi); arf_init(dlo); arf_init(dhi);
    int ok = 1;
    aff_start(a0, a1, l1, h1, l0, h0);
    if (!aff_cut(a0, lo, hi)) ok = 0;
    for (int j = 0; ok && j < n; j++) {
        /* a1 = x_j */
        if (!aff_cut(a1, lo, hi)) { ok = 0; break; }
        arb_set_interval_arf(t + j, lo, hi, PREC);
        arb_mul(t + j, t + j, twoA, PREC);
        arb_neg(t + j, t + j);
        if (j + 1 < n) {
            aff_forward(a2, a1, a0);
            aff_swap(a0, a1);
            aff_swap(a1, a2);
        }
    }
    if (ok) {
        arb_t v0, v1, w0, w1, m00, m01, m10, m11, x0, x1;
        arb_init(v0); arb_init(v1); arb_init(w0); arb_init(w1);
        arb_init(m00); arb_init(m01); arb_init(m10); arb_init(m11); arb_init(x0); arb_init(x1);
        /* u = Pi(0,m) e, Pu */
        arb_one(v0); arb_zero(v1);
        vec_run(v0, v1, t, 0, m);
        norm_lb(dlo, v0, v1); norm_ub(dhi, v0, v1);
        vec_run(v0, v1, t, m, n);
        norm_lb(nlo, v0, v1); norm_ub(nhi, v0, v1);
        ratio_bounds(q->Alo, q->Ahi, nlo, nhi, dlo, dhi);
        /* P = Pi(m, m+ell) */
        arb_one(m00); arb_zero(m01); arb_zero(m10); arb_one(m11);
        for (int j = m; j < n; j++) {
            arb_mul(x0, t + j, m00, PREC); arb_addmul(x0, Bb, m10, PREC);
            arb_mul(x1, t + j, m01, PREC); arb_addmul(x1, Bb, m11, PREC);
            arb_swap(m10, m00); arb_swap(m11, m01);
            arb_swap(m00, x0); arb_swap(m01, x1);
        }
        {
            arb_t s;
            arb_init(s);
            arb_zero(s);
            arb_srcptr ent[4] = { m00, m01, m10, m11 };
            arf_zero(q->Nlo);
            for (int i = 0; i < 4; i++) {
                arb_get_abs_ubound_arf(F1, ent[i], PREC);
                arb_set_arf(x0, F1);
                arb_addmul(s, x0, x0, PREC);
                arb_get_abs_lbound_arf(F1, ent[i], PREC);
                if (arf_cmp(F1, q->Nlo) > 0) arf_set(q->Nlo, F1);
            }
            arb_sqrt(s, s, PREC);
            arb_get_ubound_arf(q->Nhi, s, PREC);
            if (arf_cmp(q->Alo, q->Nlo) > 0) arf_set(q->Nlo, q->Alo);   /* |Pu|/|u| <= ||P|| */
            arb_clear(s);
        }
        /* y = Pi(0,ell) e, My, Me */
        arb_one(v0); arb_zero(v1);
        vec_run(v0, v1, t, 0, ell);
        norm_lb(dlo, v0, v1); norm_ub(dhi, v0, v1);
        vec_run(v0, v1, t, ell, n);
        norm_lb(nlo, v0, v1); norm_ub(nhi, v0, v1);
        ratio_bounds(q->Gylo, q->Gyhi, nlo, nhi, dlo, dhi);
        arb_one(v0); arb_zero(v1);
        vec_run(v0, v1, t, ell, n);
        norm_lb(q->Gelo, v0, v1); norm_ub(q->Gehi, v0, v1);
        arb_clear(v0); arb_clear(v1); arb_clear(w0); arb_clear(w1);
        arb_clear(m00); arb_clear(m01); arb_clear(m10); arb_clear(m11); arb_clear(x0); arb_clear(x1);
    }
    _arb_vec_clear(t, maxj);
    aff_clear(a0); aff_clear(a1); aff_clear(a2);
    arf_clear(lo); arf_clear(hi); arf_clear(nlo); arf_clear(nhi); arf_clear(dlo); arf_clear(dhi);
    return ok;
}

/* the block condition, proved for every point of the box (or the box
   holds no bounded orbit): returns 1 if proved */
static int eval_B(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    bq_t q;
    bq_init(&q);
    int res;
    if (!block_quantities(&q, ell, l1, h1, l0, h0)) res = 1;
    else {
        arb_t B, L, s, u;
        arb_init(B); arb_init(L); arb_init(s); arb_init(u);
        res = 0;
        if (arf_sgn(q.Alo) > 0 && arf_sgn(q.Gylo) > 0 && arf_sgn(q.Gelo) > 0 && arf_is_finite(q.Nhi)) {
            /* B = A sqrt(1-s^2) - N s >= g */
            arb_mul_arf(B, BP.s1, q.Alo, PREC);
            arb_mul_arf(s, BP.sigma, q.Nhi, PREC);
            arb_sub(B, B, s, PREC);
            if (arb_ge(B, BP.g)) {
                arb_get_lbound_arf(F2, B, PREC);
                /* b^ell sigma / (A B) + b^m / (Gy Ge) <= sigma */
                arb_pow_ui(L, Bb, (ulong)ell, PREC);
                arb_mul(L, L, BP.sigma, PREC);
                arb_set_arf(s, q.Alo);
                arb_mul_arf(s, s, F2, PREC);
                arb_div(L, L, s, PREC);
                arb_pow_ui(u, Bb, (ulong)BP.m, PREC);
                arb_set_arf(s, q.Gylo);
                arb_mul_arf(s, s, q.Gelo, PREC);
                arb_div(u, u, s, PREC);
                arb_add(L, L, u, PREC);
                if (arb_le(L, BP.sigma)) res = 1;
            }
        }
        arb_clear(B); arb_clear(L); arb_clear(s); arb_clear(u);
    }
    bq_clear(&q);
    return res;
}

/* the block condition fails at every point of the box: returns 1 if
   proved (a box holding a point of a bounded orbit then makes a B leaf
   containing it false) */
static int eval_B_fails(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    bq_t q;
    bq_init(&q);
    int res = 0;
    if (block_quantities(&q, ell, l1, h1, l0, h0) && arf_is_finite(q.Ahi) &&
        arf_is_finite(q.Gyhi) && arf_is_finite(q.Gehi)) {
        arb_t B, L, s, u;
        arb_init(B); arb_init(L); arb_init(s); arb_init(u);
        /* largest possible B with N = spectral norm >= Nlo */
        arb_mul_arf(B, BP.s1, q.Ahi, PREC);
        arb_mul_arf(s, BP.sigma, q.Nlo, PREC);
        arb_sub(B, B, s, PREC);
        if (arb_lt(B, BP.g)) res = 1;
        else if (arb_is_positive(B)) {
            arb_get_ubound_arf(F2, B, PREC);
            arb_pow_ui(L, Bb, (ulong)ell, PREC);
            arb_mul(L, L, BP.sigma, PREC);
            arb_set_arf(s, q.Ahi);
            arb_mul_arf(s, s, F2, PREC);
            arb_div(L, L, s, PREC);
            arb_pow_ui(u, Bb, (ulong)BP.m, PREC);
            arb_set_arf(s, q.Gyhi);
            arb_mul_arf(s, s, q.Gehi, PREC);
            arb_div(u, u, s, PREC);
            arb_add(L, L, u, PREC);
            if (arb_gt(L, BP.sigma)) res = 1;
        }
        arb_clear(B); arb_clear(L); arb_clear(s); arb_clear(u);
    }
    bq_clear(&q);
    return res;
}

/* ---- the block condition by first-order affine (Taylor) forms ----
   The orbit x_j and the tangent vectors are carried as affine forms in the
   two box coordinates, so their linear dependence on the point of the box
   is exact and only second-order terms go into the remainder.  u and y
   are normalised inside the affine algebra before the ratios A and G_y
   are taken, so the correlation between numerator and denominator is
   kept.  Used when the interval evaluation fails.                        */

static arb_t ZA, ZB, ZC, ZD;
static arf_t ZF, ZG;
static int z_init = 0;

static void zinit(void)
{
    if (z_init) return;
    arb_init(ZA); arb_init(ZB); arb_init(ZC); arb_init(ZD);
    arf_init(ZF); arf_init(ZG);
    z_init = 1;
}

/* ub of |g| + |h| into ball s (exact) and ub of r into rr (exact) */
static void aff_sr(arb_t s, arb_t rr, const aff_t x)
{
    arb_get_abs_ubound_arf(ZF, x->g, PREC);
    arb_get_abs_ubound_arf(ZG, x->h, PREC);
    arb_set_arf(s, ZF);
    arb_add_arf(s, s, ZG, PREC);
    arb_get_ubound_arf(ZF, s, PREC);
    arb_set_arf(s, ZF);
    arb_get_abs_ubound_arf(ZF, x->r, PREC);
    arb_set_arf(rr, ZF);
}

static void aff_set_ball(aff_t z, const arb_t c)
{
    arb_set(z->c, c); arb_zero(z->g); arb_zero(z->h); arb_zero(z->r);
}

/* z = x + y (z may alias x or y) */
static void aff_add2(aff_t z, const aff_t x, const aff_t y)
{
    arb_add(z->c, x->c, y->c, PREC);
    arb_add(z->g, x->g, y->g, PREC);
    arb_add(z->h, x->h, y->h, PREC);
    arb_add(z->r, x->r, y->r, PREC);
    arb_get_ubound_arf(ZF, z->r, PREC);
    arb_set_arf(z->r, ZF);
}

/* z = k x for a ball k (z may alias x) */
static void aff_scal(aff_t z, const aff_t x, const arb_t k)
{
    arb_get_abs_ubound_arf(ZF, k, PREC);
    arb_mul_arf(z->r, x->r, ZF, PREC);
    arb_get_ubound_arf(ZF, z->r, PREC);
    arb_set_arf(z->r, ZF);
    arb_mul(z->c, x->c, k, PREC);
    arb_mul(z->g, x->g, k, PREC);
    arb_mul(z->h, x->h, k, PREC);
}

/* z = x y; z must not alias x or y.
   (cx + Lx + ex)(cy + Ly + ey) = cx cy + cx Ly + cy Lx + rest,
   |rest| <= (sx + rx)(sy + ry) + |cx| ry + |cy| rx                      */
static void aff_mul(aff_t z, const aff_t x, const aff_t y)
{
    aff_sr(ZA, ZB, x);
    aff_sr(ZC, ZD, y);
    arb_add(ZA, ZA, ZB, PREC);            /* sx + rx */
    arb_add(ZC, ZC, ZD, PREC);            /* sy + ry */
    arb_mul(ZA, ZA, ZC, PREC);
    arb_get_abs_ubound_arf(ZF, x->c, PREC);
    arb_addmul_arf(ZA, ZD, ZF, PREC);     /* + |cx| ry */
    aff_sr(ZC, ZD, x);                    /* ZD = rx */
    arb_get_abs_ubound_arf(ZF, y->c, PREC);
    arb_addmul_arf(ZA, ZD, ZF, PREC);     /* + |cy| rx */
    arb_get_ubound_arf(ZF, ZA, PREC);
    arb_set_arf(z->r, ZF);
    arb_mul(z->c, x->c, y->c, PREC);
    arb_mul(z->g, x->c, y->g, PREC);
    arb_addmul(z->g, y->c, x->g, PREC);
    arb_mul(z->h, x->c, y->h, PREC);
    arb_addmul(z->h, y->c, x->h, PREC);
}

/* z = x^2; z must not alias x.  (c + L + e)^2 = c^2 + 2cL + (L + e)^2 + 2ce,
   (L + e)^2 in [0, (s + r)^2]: centre shifted by half of it              */
static void aff_sqr2(aff_t z, const aff_t x)
{
    aff_sr(ZA, ZB, x);
    arb_add(ZA, ZA, ZB, PREC);
    arb_sqr(ZA, ZA, PREC);
    arb_mul_2exp_si(ZA, ZA, -1);          /* q/2 */
    arb_sqr(z->c, x->c, PREC);
    arb_add(z->c, z->c, ZA, PREC);
    arb_get_abs_ubound_arf(ZF, x->c, PREC);
    arb_mul_arf(ZB, ZB, ZF, PREC);
    arb_mul_2exp_si(ZB, ZB, 1);           /* 2|c| r */
    arb_add(ZA, ZA, ZB, PREC);
    arb_get_ubound_arf(ZF, ZA, PREC);
    arb_set_arf(z->r, ZF);
    arb_mul(z->g, x->c, x->g, PREC);
    arb_mul_2exp_si(z->g, z->g, 1);
    arb_mul(z->h, x->c, x->h, PREC);
    arb_mul_2exp_si(z->h, z->h, 1);
}

/* bounds of the range */
static void aff_lbound(arf_t lo, const aff_t x)
{
    aff_sr(ZA, ZB, x);
    arb_add(ZA, ZA, ZB, PREC);
    arb_sub(ZA, x->c, ZA, PREC);
    arb_get_lbound_arf(lo, ZA, PREC);
}
static void aff_ubound_abs(arf_t hi, const aff_t x)
{
    aff_sr(ZA, ZB, x);
    arb_add(ZA, ZA, ZB, PREC);
    arb_get_abs_ubound_arf(ZF, x->c, PREC);
    arb_add_arf(ZA, ZA, ZF, PREC);
    arb_get_ubound_arf(hi, ZA, PREC);
}

/* z = x^(-1/2) on a positive range: returns 0 if the range is not
   positive.  f(c + L + e) = f(c) + f'(c) L + f'(c) e + R,
   |R| <= (1/2) max|f''| (s + r)^2,  f'' = (3/4) y^(-5/2) at the lower bound */
static int aff_invsqrt(aff_t z, const aff_t x)
{
    arf_t lo;
    arf_init(lo);
    aff_lbound(lo, x);
    if (arf_sgn(lo) <= 0) { arf_clear(lo); return 0; }
    arb_t f, d, mq;
    arb_init(f); arb_init(d); arb_init(mq);
    arb_rsqrt(f, x->c, PREC);                       /* c^(-1/2) */
    arb_div(d, f, x->c, PREC);
    arb_mul_2exp_si(d, d, -1);
    arb_neg(d, d);                                  /* f'(c) = -c^(-3/2)/2 */
    arb_set_arf(mq, lo);
    arb_rsqrt(mq, mq, PREC);
    arb_pow_ui(mq, mq, 5, PREC);
    arb_mul_ui(mq, mq, 3, PREC);
    arb_mul_2exp_si(mq, mq, -3);                    /* (1/2)(3/4) lo^(-5/2) */
    aff_sr(ZA, ZB, x);
    arb_add(ZC, ZA, ZB, PREC);
    arb_sqr(ZC, ZC, PREC);
    arb_mul(ZC, ZC, mq, PREC);
    arb_get_abs_ubound_arf(ZF, d, PREC);
    arb_addmul_arf(ZC, ZB, ZF, PREC);
    arb_get_ubound_arf(ZF, ZC, PREC);
    arb_mul(z->g, x->g, d, PREC);
    arb_mul(z->h, x->h, d, PREC);
    arb_set(z->c, f);
    arb_set_arf(z->r, ZF);
    arb_clear(f); arb_clear(d); arb_clear(mq);
    arf_clear(lo);
    return 1;
}

/* v <- D_j v for j in [j0, j1) with affine t_j */
static void affvec_run(aff_t v0, aff_t v1, aff_struct *t, int j0, int j1, aff_t tmp1, aff_t tmp2)
{
    for (int j = j0; j < j1; j++) {
        aff_mul(tmp1, t + j, v0);
        aff_scal(tmp2, v1, Bb);
        aff_add2(tmp1, tmp1, tmp2);
        aff_swap(v1, v0);
        aff_swap(v0, tmp1);
    }
}

/* |v|^2 lower bound, as a lower bound of |v| */
static void affvec_norm_lb(arf_t res, const aff_t v0, const aff_t v1, aff_t t1, aff_t t2)
{
    aff_sqr2(t1, v0);
    aff_sqr2(t2, v1);
    aff_add2(t1, t1, t2);
    aff_lbound(res, t1);
    if (arf_sgn(res) <= 0) { arf_zero(res); return; }
    arb_set_arf(ZA, res);
    arb_sqrt(ZA, ZA, PREC);
    arb_get_lbound_arf(res, ZA, PREC);
    if (arf_sgn(res) < 0) arf_zero(res);
}

/* normalise (v0, v1) to unit length; returns 0 if |v| may vanish */
static int affvec_normalise(aff_t v0, aff_t v1, aff_t t1, aff_t t2, aff_t t3)
{
    aff_sqr2(t1, v0);
    aff_sqr2(t2, v1);
    aff_add2(t1, t1, t2);
    if (!aff_invsqrt(t3, t1)) return 0;
    aff_mul(t1, v0, t3);
    aff_swap(v0, t1);
    aff_mul(t1, v1, t3);
    aff_swap(v1, t1);
    return 1;
}

static int eval_B_aff(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    zinit();
    int m = BP.m, n = m + ell;
    aff_struct *x = flint_malloc(sizeof(aff_struct) * (n + 1));
    aff_struct *t = flint_malloc(sizeof(aff_struct) * n);
    for (int j = 0; j <= n; j++) aff_init(x + j);
    for (int j = 0; j < n; j++) aff_init(t + j);
    aff_t xm, v0, v1, w0, w1, p0, p1, q0, q1, s1, s2, s3;
    aff_init(xm); aff_init(v0); aff_init(v1); aff_init(w0); aff_init(w1);
    aff_init(p0); aff_init(p1); aff_init(q0); aff_init(q1);
    aff_init(s1); aff_init(s2); aff_init(s3);
    arf_t lo, hi, Alo, Gylo, Gelo, Nhi;
    arf_init(lo); arf_init(hi); arf_init(Alo); arf_init(Gylo); arf_init(Gelo); arf_init(Nhi);
    arb_t mt;
    arb_init(mt);
    arb_neg(mt, twoA);
    int res = 0, bounded = 1;

    aff_start(xm, x + 0, l1, h1, l0, h0);
    if (!aff_cut(xm, lo, hi)) bounded = 0;
    for (int j = 0; bounded && j < n; j++) {
        if (!aff_cut(x + j, lo, hi)) { bounded = 0; break; }
        aff_scal(t + j, x + j, mt);
        if (j + 1 < n) aff_forward(x + j + 1, x + j, j == 0 ? xm : x + j - 1);
    }
    if (!bounded) { res = 1; goto out; }

    /* u = Pi(0,m) e, normalised; A = |P u_hat| */
    aff_set_ball(v0, ZA); arb_one(v0->c); aff_set_ball(v1, ZA); arb_zero(v1->c);
    arb_zero(v0->g); arb_zero(v0->h); arb_zero(v0->r);
    affvec_run(v0, v1, t, 0, m, s1, s2);
    if (!affvec_normalise(v0, v1, s1, s2, s3)) goto out;
    /* columns of P */
    aff_set_ball(p0, ZA); arb_one(p0->c); aff_set_ball(p1, ZA); arb_zero(p1->c);
    arb_zero(p0->g); arb_zero(p0->h); arb_zero(p0->r);
    affvec_run(p0, p1, t, m, n, s1, s2);                 /* P e1 */
    aff_set_ball(q0, ZA); arb_zero(q0->c); aff_set_ball(q1, ZA); arb_one(q1->c);
    arb_zero(q1->g); arb_zero(q1->h); arb_zero(q1->r);
    affvec_run(q0, q1, t, m, n, s1, s2);                 /* P e2 */
    /* N: Frobenius upper bound */
    {
        arb_t s;
        arb_init(s);
        arb_zero(s);
        aff_struct *ent[4] = { p0, p1, q0, q1 };
        for (int i = 0; i < 4; i++) {
            aff_ubound_abs(hi, ent[i]);
            arb_set_arf(ZD, hi);
            arb_addmul(s, ZD, ZD, PREC);
        }
        arb_sqrt(s, s, PREC);
        arb_get_ubound_arf(Nhi, s, PREC);
        arb_clear(s);
    }
    /* P u_hat = u0 P e1 + u1 P e2 */
    aff_mul(w0, v0, p0); aff_mul(s1, v1, q0); aff_add2(w0, w0, s1);
    aff_mul(w1, v0, p1); aff_mul(s1, v1, q1); aff_add2(w1, w1, s1);
    affvec_norm_lb(Alo, w0, w1, s1, s2);
    /* y = Pi(0,ell) e normalised; G_y = |M y_hat|; G_e = |M e| */
    aff_set_ball(v0, ZA); arb_one(v0->c); aff_set_ball(v1, ZA); arb_zero(v1->c);
    arb_zero(v0->g); arb_zero(v0->h); arb_zero(v0->r);
    affvec_run(v0, v1, t, 0, ell, s1, s2);
    if (!affvec_normalise(v0, v1, s1, s2, s3)) goto out;
    affvec_run(v0, v1, t, ell, n, s1, s2);
    affvec_norm_lb(Gylo, v0, v1, s1, s2);
    aff_set_ball(v0, ZA); arb_one(v0->c); aff_set_ball(v1, ZA); arb_zero(v1->c);
    arb_zero(v0->g); arb_zero(v0->h); arb_zero(v0->r);
    affvec_run(v0, v1, t, ell, n, s1, s2);
    affvec_norm_lb(Gelo, v0, v1, s1, s2);

    if (arf_sgn(Alo) > 0 && arf_sgn(Gylo) > 0 && arf_sgn(Gelo) > 0 && arf_is_finite(Nhi)) {
        arb_t B, L, s, u;
        arb_init(B); arb_init(L); arb_init(s); arb_init(u);
        arb_mul_arf(B, BP.s1, Alo, PREC);
        arb_mul_arf(s, BP.sigma, Nhi, PREC);
        arb_sub(B, B, s, PREC);
        if (arb_ge(B, BP.g)) {
            arb_get_lbound_arf(ZF, B, PREC);
            arb_pow_ui(L, Bb, (ulong)ell, PREC);
            arb_mul(L, L, BP.sigma, PREC);
            arb_set_arf(s, Alo);
            arb_mul_arf(s, s, ZF, PREC);
            arb_div(L, L, s, PREC);
            arb_pow_ui(u, Bb, (ulong)m, PREC);
            arb_set_arf(s, Gylo);
            arb_mul_arf(s, s, Gelo, PREC);
            arb_div(u, u, s, PREC);
            arb_add(L, L, u, PREC);
            if (arb_le(L, BP.sigma)) res = 1;
        }
        arb_clear(B); arb_clear(L); arb_clear(s); arb_clear(u);
    }
out:
    for (int j = 0; j <= n; j++) aff_clear(x + j);
    for (int j = 0; j < n; j++) aff_clear(t + j);
    flint_free(x); flint_free(t);
    aff_clear(xm); aff_clear(v0); aff_clear(v1); aff_clear(w0); aff_clear(w1);
    aff_clear(p0); aff_clear(p1); aff_clear(q0); aff_clear(q1);
    aff_clear(s1); aff_clear(s2); aff_clear(s3);
    arf_clear(lo); arf_clear(hi); arf_clear(Alo); arf_clear(Gylo); arf_clear(Gelo); arf_clear(Nhi);
    arb_clear(mt);
    return res;
}

/* ---- the block condition by slopes ----
   A tangent vector v_c = (xi_c, xi_{c-1}) with xi_c != 0 is its scalar
   xi_c and its slope s_c = xi_{c-1} / xi_c.  One step: xi_{c+1} = g xi_c with
   g = t_c + b s_c, and s_{c+1} = 1 / g.  When g may be small the next slope
   would be huge, so two steps are taken at once:
   xi_{c+2} = t_{c+1} xi_{c+1} + b xi_c = G xi_c with G = t_{c+1} g + b, and
   s_{c+2} = xi_{c+1} / xi_{c+2} = g / G.
   A state (c, s_c) stands at boundary k when c = k or c = k - 1; the norm
   there is |xi_c| sqrt(1 + s_c^2) if c = k, and
   |xi_{k-1}| sqrt(1 + g^2) (v_k = xi_{k-1} (g, 1)) if c = k - 1.
   Ratios |v_k| / |v_i| are products of one-dimensional factors: no 2-vector
   is ever wrapped.  The evaluation gives up when a factor may vanish.     */

typedef struct { int c; arb_t s; arf_t plo, phi; int ok; int useS; } slope_t;
/* slopes of Pi(0, k) e known by other means (affine_slopes), k <= SL_n */
static arb_ptr SL_S = NULL;
static int *SL_ok = NULL;
static int SL_n = -1;
static int SLOPE_TAU = -2;   /* two steps when |g| may be below 2^SLOPE_TAU */

static void slope_init(slope_t *q) { arf_init(q->plo); arf_init(q->phi); arb_init(q->s); q->c = 0; q->ok = 1; }
static void slope_clear(slope_t *q) { arf_clear(q->plo); arf_clear(q->phi); arb_clear(q->s); }

static void slope_start(slope_t *q, int c)        /* v_c = e = (1, 0) */
{
    q->c = c; arb_zero(q->s); arf_one(q->plo); arf_one(q->phi); q->ok = 1; q->useS = 0;
}

/* narrow q->s by the known slope at q->c (q follows Pi(0, .) e) */
static void slope_useS(slope_t *q)
{
    if (!q->useS || q->c > SL_n || !SL_ok[q->c]) return;
    arb_t u;
    arb_init(u);
    if (arb_intersection(u, q->s, SL_S + q->c, PREC)) arb_swap(q->s, u);
    arb_clear(u);
}

static void slope_mulprod(slope_t *q, const arb_t g)
{
    arb_t u;
    arb_init(u);
    arb_get_abs_lbound_arf(F1, g, PREC);
    arb_set_arf(u, q->plo); arb_mul_arf(u, u, F1, PREC); arb_get_lbound_arf(q->plo, u, PREC);
    arb_get_abs_ubound_arf(F1, g, PREC);
    arb_set_arf(u, q->phi); arb_mul_arf(u, u, F1, PREC); arb_get_ubound_arf(q->phi, u, PREC);
    arb_clear(u);
}

/* advance to boundary k (products accumulate) */
static void slope_advance(slope_t *q, arb_srcptr t, int k)
{
    arb_t g, G;
    arb_init(g); arb_init(G);
    while (q->ok && q->c < k - 1) {
        int c = q->c;
        arb_mul(g, Bb, q->s, PREC);
        arb_add(g, g, t + c, PREC);
        arb_get_abs_lbound_arf(F1, g, PREC);
        int two = arf_cmp_2exp_si(F1, SLOPE_TAU) < 0;  /* |g| may be below 2^TAU */
        if (two) {
            arb_mul(G, t + c + 1, g, PREC);
            arb_add(G, G, Bb, PREC);
            if (arb_contains_zero(G)) two = 0;
        }
        if (two) {                                  /* two steps */
            slope_mulprod(q, G);
            arb_div(q->s, g, G, PREC);
            q->c = c + 2;
            slope_useS(q);
        } else {                                    /* one step */
            if (arb_contains_zero(g)) { q->ok = 0; break; }
            slope_mulprod(q, g);
            arb_inv(q->s, g, PREC);
            q->c = c + 1;
            slope_useS(q);
        }
    }
    arb_clear(g); arb_clear(G);
}

/* sqrt(1 + x^2) bounds for the norm factor of state q at boundary k */
static void slope_normfac(arf_t res, const slope_t *q, arb_srcptr t, int k, int upper)
{
    arb_t x, u;
    arb_init(x); arb_init(u);
    if (q->c == k) arb_set(x, q->s);
    else { arb_mul(x, Bb, q->s, PREC); arb_add(x, x, t + q->c, PREC); }
    if (upper) arb_get_abs_ubound_arf(F2, x, PREC); else arb_get_abs_lbound_arf(F2, x, PREC);
    arb_set_arf(u, F2);
    arb_sqr(u, u, PREC);
    arb_add_ui(u, u, 1, PREC);
    arb_sqrt(u, u, PREC);
    if (upper) arb_get_ubound_arf(res, u, PREC); else arb_get_lbound_arf(res, u, PREC);
    arb_clear(x); arb_clear(u);
}

/* |v_k| / |v_i| bounds: q stands at boundary i on entry; advances to k */
static void slope_ratio(arf_t lo, arf_t hi, slope_t *q, arb_srcptr t, int i, int k)
{
    arf_t ni_lo, ni_hi, nk_lo, nk_hi;
    arf_init(ni_lo); arf_init(ni_hi); arf_init(nk_lo); arf_init(nk_hi);
    slope_normfac(ni_lo, q, t, i, 0);
    slope_normfac(ni_hi, q, t, i, 1);
    arf_one(q->plo); arf_one(q->phi);
    slope_advance(q, t, k);
    if (q->ok) {
        slope_normfac(nk_lo, q, t, k, 0);
        slope_normfac(nk_hi, q, t, k, 1);
        arb_t u;
        arb_init(u);
        arb_set_arf(u, q->plo); arb_mul_arf(u, u, nk_lo, PREC); arb_div_arf(u, u, ni_hi, PREC);
        arb_get_lbound_arf(lo, u, PREC);
        if (arf_sgn(lo) < 0) arf_zero(lo);
        arb_set_arf(u, q->phi); arb_mul_arf(u, u, nk_hi, PREC); arb_div_arf(u, u, ni_lo, PREC);
        arb_get_ubound_arf(hi, u, PREC);
        arb_clear(u);
    }
    arf_clear(ni_lo); arf_clear(ni_hi); arf_clear(nk_lo); arf_clear(nk_hi);
}

/* t_j balls along the orbit (affine enclosures, cut); 0 = no bounded orbit */
/* bounds for x_0 .. x_{CLIP_n - 1} from contract_orbit (0: none) */
static int CLIP_n = 0;
static arf_struct *CLIP_lo, *CLIP_hi;

static int orbit_t(arb_ptr t, int n, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    aff_t a0, a1, a2;
    arf_t lo, hi;
    aff_init(a0); aff_init(a1); aff_init(a2);
    arf_init(lo); arf_init(hi);
    int ok = 1;
    aff_start(a0, a1, l1, h1, l0, h0);
    if (!aff_cut(a0, lo, hi)) ok = 0;
    for (int j = 0; ok && j < n; j++) {
        if (!aff_cut(a1, lo, hi)) { ok = 0; break; }
        if (j < CLIP_n && (arf_cmp(lo, CLIP_lo + j) < 0 || arf_cmp(hi, CLIP_hi + j) > 0)) {
            double w0 = width_d(lo, hi);
            if (!isect(lo, hi, CLIP_lo + j, CLIP_hi + j)) { ok = 0; break; }
            /* keep the affine form unless the bound is much tighter */
            if (width_d(lo, hi) < 0.5 * w0) aff_set_interval(a1, lo, hi);
        }
        arb_set_interval_arf(t + j, lo, hi, PREC);
        arb_mul(t + j, t + j, twoA, PREC);
        arb_neg(t + j, t + j);
        if (j + 1 < n) {
            aff_forward(a2, a1, a0);
            aff_swap(a0, a1);
            aff_swap(a1, a2);
        }
    }
    aff_clear(a0); aff_clear(a1); aff_clear(a2);
    arf_clear(lo); arf_clear(hi);
    return ok;
}

/* Slope s = xi_{k-1} / xi_k of v_k = Pi(0, k) e from affine forms in the
   cell parameters.  (V0, V1) = c + g d1 + h d2 + (e0, e1), |d_i| <= 1,
   |e_i| <= r_i; V1 / V0 is linear-fractional in (d1, d2, e0, e1), so when
   V0 keeps one sign on that box its extremes are at the 16 vertices.
   Returns 0 when V0 may vanish. */
static int aff_ratio(arb_t s, const aff_t V1, const aff_t V0)   /* V1 / V0 */
{
    arf_t lo, hi, mn, mx;
    arf_init(lo); arf_init(hi); arf_init(mn); arf_init(mx);
    int ok = 0;
    aff_bounds(lo, hi, V0);
    if (arf_sgn(lo) > 0 || arf_sgn(hi) < 0) {
        arb_t N, D, u;
        arb_init(N); arb_init(D); arb_init(u);
        arf_struct r0[1], r1[1];
        arf_init(r0); arf_init(r1);
        arb_get_abs_ubound_arf(r0, V0->r, PREC);
        arb_get_abs_ubound_arf(r1, V1->r, PREC);
        int first = 1;
        for (int v = 0; v < 16; v++) {
            arb_set(D, V0->c); arb_set(N, V1->c);
            if (v & 1) { arb_add(D, D, V0->g, PREC); arb_add(N, N, V1->g, PREC); }
            else { arb_sub(D, D, V0->g, PREC); arb_sub(N, N, V1->g, PREC); }
            if (v & 2) { arb_add(D, D, V0->h, PREC); arb_add(N, N, V1->h, PREC); }
            else { arb_sub(D, D, V0->h, PREC); arb_sub(N, N, V1->h, PREC); }
            if (v & 4) arb_add_arf(D, D, r0, PREC); else arb_sub_arf(D, D, r0, PREC);
            if (v & 8) arb_add_arf(N, N, r1, PREC); else arb_sub_arf(N, N, r1, PREC);
            arb_div(u, N, D, PREC);
            if (!arb_is_finite(u)) { first = -1; break; }
            arb_get_lbound_arf(lo, u, PREC);
            arb_get_ubound_arf(hi, u, PREC);
            if (first || arf_cmp(lo, mn) < 0) arf_set(mn, lo);
            if (first || arf_cmp(hi, mx) > 0) arf_set(mx, hi);
            first = 0;
        }
        if (first == 0) { arb_set_interval_arf(s, mn, mx, PREC); ok = 1; }
        arf_clear(r0); arf_clear(r1);
        arb_clear(N); arb_clear(D); arb_clear(u);
    }
    arf_clear(lo); arf_clear(hi); arf_clear(mn); arf_clear(mx);
    return ok;
}

static int aff_slope(arb_t s, const aff_t V0, const aff_t V1) { return aff_ratio(s, V1, V0); }

static void aff_copy(aff_t y, const aff_t x)
{
    arb_set(y->c, x->c); arb_set(y->g, x->g); arb_set(y->h, x->h); arb_set(y->r, x->r);
}

/* copies of v_k = Pi(0, k) e as affine forms at k = SV_k[i], i < 3 */
static int SV_k[3] = { -1, -1, -1 }, SV_have[3];
static aff_struct SV0[3], SV1[3];
static int SV_init = 0;

/* lower bound of |v_k| / |v_i| from the affine copies (0: none) */
static void aff_norm_ratio_lb(arf_t res, int ik, int ii)
{
    arf_zero(res);
    if (!SV_have[ik] || !SV_have[ii]) return;
    aff_struct *Vk[2] = { SV0 + ik, SV1 + ik }, *Vi[2] = { SV0 + ii, SV1 + ii };
    arf_t lo, hi, bk, bi;
    arf_init(lo); arf_init(hi); arf_init(bk); arf_init(bi);
    /* main component: the one bounded farther from 0 */
    int ck = 0, ci = 0;
    for (int pass = 0; pass < 2; pass++) {
        aff_struct **V = pass ? Vi : Vk;
        arf_t best;
        arf_init(best);
        int c = 0;
        for (int j = 0; j < 2; j++) {
            aff_bounds(lo, hi, V[j]);
            arf_t d;
            arf_init(d);
            if (arf_sgn(lo) > 0) arf_set(d, lo);
            else if (arf_sgn(hi) < 0) arf_neg(d, hi);
            else arf_zero(d);
            if (j == 0 || arf_cmp(d, best) > 0) { arf_set(best, d); c = j; }
            arf_clear(d);
        }
        if (pass) ci = c; else ck = c;
        arf_clear(best);
    }
    arb_t r, qk, qi, u, w;
    arb_init(r); arb_init(qk); arb_init(qi); arb_init(u); arb_init(w);
    if (aff_ratio(r, Vk[ck], Vi[ci]) && aff_ratio(qk, Vk[1 - ck], Vk[ck]) && aff_ratio(qi, Vi[1 - ci], Vi[ci])) {
        arb_get_abs_lbound_arf(lo, r, PREC);
        arb_get_abs_lbound_arf(bk, qk, PREC);
        arb_get_abs_ubound_arf(bi, qi, PREC);
        arb_set_arf(u, bk); arb_sqr(u, u, PREC); arb_add_ui(u, u, 1, PREC); arb_sqrt(u, u, PREC);
        arb_set_arf(w, bi); arb_sqr(w, w, PREC); arb_add_ui(w, w, 1, PREC); arb_sqrt(w, w, PREC);
        arb_div(u, u, w, PREC);
        arb_mul_arf(u, u, lo, PREC);
        arb_get_lbound_arf(res, u, PREC);
        if (arf_sgn(res) < 0) arf_zero(res);
    }
    arb_clear(r); arb_clear(qk); arb_clear(qi); arb_clear(u); arb_clear(w);
    arf_clear(lo); arf_clear(hi); arf_clear(bk); arf_clear(bi);
}

/* affine slopes of Pi(0, k) e for the k <= K with want[k] set (into S[k],
   okS[k] = 1 when found) */
static void affine_slopes(arb_ptr S, int *okS, const char *want, int K,
                          const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    zinit();
    for (int k = 0; k <= K; k++) okS[k] = 0;
    if (!SV_init) { for (int i = 0; i < 3; i++) { aff_init(SV0 + i); aff_init(SV1 + i); } SV_init = 1; }
    SV_have[0] = SV_have[1] = SV_have[2] = 0;
    aff_struct *x = flint_malloc(sizeof(aff_struct) * (K + 1));
    aff_struct *t = flint_malloc(sizeof(aff_struct) * (K + 1));
    for (int j = 0; j <= K; j++) { aff_init(x + j); aff_init(t + j); }
    aff_t xm, v0, v1, s1a, s2a;
    aff_init(xm); aff_init(v0); aff_init(v1); aff_init(s1a); aff_init(s2a);
    arf_t lo, hi;
    arf_init(lo); arf_init(hi);
    arb_t mt;
    arb_init(mt);
    arb_neg(mt, twoA);
    int bounded = 1;
    aff_start(xm, x + 0, l1, h1, l0, h0);
    if (!aff_cut(xm, lo, hi)) bounded = 0;
    for (int j = 0; bounded && j < K; j++) {
        if (!aff_cut(x + j, lo, hi)) { bounded = 0; break; }
        if (j < CLIP_n && (arf_cmp(lo, CLIP_lo + j) < 0 || arf_cmp(hi, CLIP_hi + j) > 0)) {
            double w0 = width_d(lo, hi);
            if (!isect(lo, hi, CLIP_lo + j, CLIP_hi + j)) { bounded = 0; break; }
            if (width_d(lo, hi) < 0.5 * w0) aff_set_interval(x + j, lo, hi);
        }
        aff_scal(t + j, x + j, mt);
        if (j + 1 < K) aff_forward(x + j + 1, x + j, j == 0 ? xm : x + j - 1);
    }
    if (bounded) {
        aff_set_ball(v0, ZA); arb_one(v0->c); aff_set_ball(v1, ZA); arb_zero(v1->c);
        arb_zero(v0->g); arb_zero(v0->h); arb_zero(v0->r);
        arb_zero(v1->g); arb_zero(v1->h); arb_zero(v1->r);
        for (int i = 0; i < 3; i++)
            if (SV_k[i] == 0) { aff_copy(SV0 + i, v0); aff_copy(SV1 + i, v1); SV_have[i] = 1; }
        for (int k = 1; k <= K; k++) {
            affvec_run(v0, v1, t, k - 1, k, s1a, s2a);
            if (want[k]) okS[k] = aff_slope(S + k, v0, v1);
            for (int i = 0; i < 3; i++)
                if (SV_k[i] == k) { aff_copy(SV0 + i, v0); aff_copy(SV1 + i, v1); SV_have[i] = 1; }
        }
    }
    for (int j = 0; j <= K; j++) { aff_clear(x + j); aff_clear(t + j); }
    flint_free(x); flint_free(t);
    aff_clear(xm); aff_clear(v0); aff_clear(v1); aff_clear(s1a); aff_clear(s2a);
    arf_clear(lo); arf_clear(hi);
    arb_clear(mt);
}

/* replace or narrow the state of q at boundary k by the slope sk */
static void slope_fix(slope_t *q, int k, const arb_t sk, int have)
{
    if (!have) return;
    if (q->ok && q->c == k) {
        arb_t u;
        arb_init(u);
        if (arb_intersection(u, q->s, sk, PREC)) arb_swap(q->s, u);
        arb_clear(u);
        return;
    }
    q->c = k; arb_set(q->s, sk); q->ok = 1;
}

static int SLOPE_AFF = 1;   /* affine slopes: 1 at m and ell, 2 at every step */
static int eval_B_slope(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    int m = BP.m, n = m + ell;
    arb_ptr t = _arb_vec_init(n);
    slope_t q;
    slope_init(&q);
    arb_t s0, sm, sAm, sAl;
    arb_init(s0); arb_init(sm); arb_init(sAm); arb_init(sAl);
    int okk[2] = { 0, 0 };
    arb_ptr S = _arb_vec_init(n + 1);
    int *okS = flint_calloc(n + 1, sizeof(int));
    char *want = flint_calloc(n + 1, 1);
    arf_t Alo, Gylo, Gelo, Nhi, x, hi1, hi2;
    arf_init(Alo); arf_init(Gylo); arf_init(Gelo); arf_init(Nhi); arf_init(x); arf_init(hi1); arf_init(hi2);
    int res = 0;
    if (!orbit_t(t, n, l1, h1, l0, h0)) { res = 1; goto out; }
    if (SLOPE_AFF) {
        if (SLOPE_AFF >= 2) {
            for (int k = 1; k <= n; k++) want[k] = 1;
            SV_k[0] = m; SV_k[1] = ell; SV_k[2] = n;
        } else SV_k[0] = SV_k[1] = SV_k[2] = -1;
        want[m] = want[ell] = 1;
        affine_slopes(S, okS, want, SLOPE_AFF >= 2 ? n : (m > ell ? m : ell), l1, h1, l0, h0);
        if (okS[m]) { okk[0] = 1; arb_set(sAm, S + m); }
        if (okS[ell]) { okk[1] = 1; arb_set(sAl, S + ell); }
        if (SLOPE_AFF >= 2) { SL_S = S; SL_ok = okS; SL_n = n; }
    }
    /* A = |v_n| / |v_m| for v from e at 0 */
    slope_start(&q, 0);
    q.useS = 1;
    slope_advance(&q, t, m);
    slope_fix(&q, m, sAm, okk[0]);
    if (q.ok) slope_ratio(Alo, x, &q, t, m, n);
    if (!q.ok) arf_zero(Alo);
    if (SLOPE_AFF >= 2) {
        /* A = |v_n| / |v_m| also from the affine copies */
        aff_norm_ratio_lb(x, 2, 0);
        if (arf_cmp(x, Alo) > 0) arf_set(Alo, x);
    }
    if (arf_sgn(Alo) <= 0) goto out;
    q.ok = 1;
    /* N: Frobenius of P from |P e1| and |P e2| = b |Pi(m+1, n) e1| */
    {
        /* |P e1| and |P e2| = b |Pi(m+1, n) e1| by slopes; where a slope
           step fails, by interval vectors (an upper bound needs no slope) */
        int nok = 1;
        arb_t u, w;
        arb_init(u); arb_init(w);
        slope_start(&q, m);
        slope_ratio(x, hi1, &q, t, m, n);
        if (!q.ok) {
            arb_one(u); arb_zero(w);
            vec_run(u, w, t, m, n);
            norm_ub(hi1, u, w);
            q.ok = 1;
        }
        slope_start(&q, m + 1);
        slope_ratio(x, hi2, &q, t, m + 1, n);
        if (q.ok) {
            arb_set_arf(w, hi2); arb_mul(w, w, Bb, PREC);
            arb_get_ubound_arf(hi2, w, PREC);
        } else {
            arb_zero(u); arb_one(w);
            vec_run(u, w, t, m, n);
            norm_ub(hi2, u, w);
            q.ok = 1;
        }
        if (!arf_is_finite(hi1) || !arf_is_finite(hi2)) nok = 0;
        if (!nok) { arb_clear(u); arb_clear(w); goto out; }
        arb_set_arf(u, hi1); arb_sqr(u, u, PREC);
        arb_set_arf(w, hi2);
        arb_addmul(u, w, w, PREC);
        arb_sqrt(u, u, PREC);
        arb_get_ubound_arf(Nhi, u, PREC);
        arb_clear(u); arb_clear(w);
    }
    /* G_y = |v_n| / |v_ell| for v from e at 0 */
    slope_start(&q, 0);
    q.useS = 1;
    slope_advance(&q, t, ell);
    slope_fix(&q, ell, sAl, okk[1]);
    if (q.ok) slope_ratio(Gylo, x, &q, t, ell, n);
    if (!q.ok) arf_zero(Gylo);
    if (SLOPE_AFF >= 2) {
        aff_norm_ratio_lb(x, 2, 1);
        if (arf_cmp(x, Gylo) > 0) arf_set(Gylo, x);
    }
    if (arf_sgn(Gylo) <= 0) goto out;
    q.ok = 1;
    /* G_e = |M e| */
    slope_start(&q, ell);
    slope_ratio(Gelo, x, &q, t, ell, n);
    if (!q.ok) goto out;
    if (arf_sgn(Alo) > 0 && arf_sgn(Gylo) > 0 && arf_sgn(Gelo) > 0 && arf_is_finite(Nhi)) {
        arb_t B, L, s, u;
        arb_init(B); arb_init(L); arb_init(s); arb_init(u);
        arb_mul_arf(B, BP.s1, Alo, PREC);
        arb_mul_arf(s, BP.sigma, Nhi, PREC);
        arb_sub(B, B, s, PREC);
        if (arb_ge(B, BP.g)) {
            arb_get_lbound_arf(x, B, PREC);
            arb_pow_ui(L, Bb, (ulong)ell, PREC);
            arb_mul(L, L, BP.sigma, PREC);
            arb_set_arf(s, Alo);
            arb_mul_arf(s, s, x, PREC);
            arb_div(L, L, s, PREC);
            arb_pow_ui(u, Bb, (ulong)m, PREC);
            arb_set_arf(s, Gylo);
            arb_mul_arf(s, s, Gelo, PREC);
            arb_div(u, u, s, PREC);
            arb_add(L, L, u, PREC);
            if (arb_le(L, BP.sigma)) res = 1;
        }
        arb_clear(B); arb_clear(L); arb_clear(s); arb_clear(u);
    }
out:
    _arb_vec_clear(t, n);
    slope_clear(&q);
    arb_clear(s0); arb_clear(sm); arb_clear(sAm); arb_clear(sAl);
    _arb_vec_clear(S, n + 1); flint_free(okS); flint_free(want);
    SL_S = NULL; SL_ok = NULL; SL_n = -1;
    arf_clear(Alo); arf_clear(Gylo); arf_clear(Gelo); arf_clear(Nhi); arf_clear(x);
    arf_clear(hi1); arf_clear(hi2);
    return res;
}

/* the slope evaluation with two-step merging below |g| = 1/4, then below 1/64 */
static int eval_B_slope2(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    SLOPE_TAU = -2;
    if (eval_B_slope(ell, l1, h1, l0, h0)) return 1;
    SLOPE_TAU = -6;
    int r = eval_B_slope(ell, l1, h1, l0, h0);
    SLOPE_TAU = -2;
    return r;
}

/* the same with affine slopes at every step */
static int eval_B_slope2a(int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    SLOPE_AFF = 2;
    int r = eval_B_slope2(ell, l1, h1, l0, h0);
    SLOPE_AFF = 1;
    return r;
}

/* Contraction for leaves.  Every bounded orbit has every x_j in [-R, R]
   (j in Z), so the three rules of F2 (which hold for every orbit of the
   map, at every index) narrow the enclosures of x_{-1-WB} .. x_{n-1+WF}
   of the bounded orbits through the cell.  The rules are applied at the
   indices whose three neighbours all lie in the window (no wrap-around).
   Returns 0 if no bounded orbit meets the cell; else stores bounds for
   x_0 .. x_{n-1} in CLIP and the narrowed cell in (l1,h1,l0,h0). */
static int CONTRACT_WB = 12, CONTRACT_WF = 24;
static int contract_orbit(int n, arf_t l1, arf_t h1, arf_t l0, arf_t h0)
{
    static box_t X;
    static int Xp = 0;
    static double *w;
    static int *q;
    static char *inq;
    int WB = CONTRACT_WB, P = WB + 2 + n + CONTRACT_WF;
    if (Xp < P) {
        if (Xp) { box_clear(X); free(w); free(q); free(inq); }
        box_init(X, P);
        w = malloc(sizeof(double) * P); q = malloc(sizeof(int) * P); inq = malloc(P);
        Xp = P;
        if (!CLIP_lo) {
            CLIP_lo = flint_malloc(sizeof(arf_struct) * 1024);
            CLIP_hi = flint_malloc(sizeof(arf_struct) * 1024);
            for (int j = 0; j < 1024; j++) { arf_init(CLIP_lo + j); arf_init(CLIP_hi + j); }
        }
    }
    if (n > 1024) return 1;
    X->p = P;      /* prop_k reads X->p only for wrap-around, unused here */
    for (int k = 0; k < P; k++) { arf_set(X->lo + k, Rneg); arf_set(X->hi + k, Rup); }
    if (!isect(X->lo + WB, X->hi + WB, l1, h1) || !isect(X->lo + WB + 1, X->hi + WB + 1, l0, h0)) return 0;
    int head = 0, cnt = 0;
    for (int k = 0; k < P; k++) { w[k] = width_d(X->lo + k, X->hi + k); inq[k] = 0; }
#define PUSHC(j) do { int j_ = (j); if (j_ >= 1 && j_ <= P - 2 && !inq[j_]) { \
        inq[j_] = 1; q[(head + cnt) % P] = j_; cnt++; } } while (0)
    for (int k = 1; k <= P - 2; k++) PUSHC(k);
    long evals = 0;
    while (cnt > 0 && evals < 40L * P) {
        int k = q[head];
        head = (head + 1) % P; cnt--;
        inq[k] = 0;
        evals++;
        if (!prop_k(X, k, PR_FWD | PR_BWD | PR_SQ)) return 0;
        for (int d = -1; d <= 1; d++) {
            int j = k + d;
            double nw = width_d(X->lo + j, X->hi + j);
            if (nw < 0.9 * w[j]) { w[j] = nw; PUSHC(j - 1); PUSHC(j); PUSHC(j + 1); }
        }
    }
#undef PUSHC
    arf_set(l1, X->lo + WB); arf_set(h1, X->hi + WB);
    arf_set(l0, X->lo + WB + 1); arf_set(h0, X->hi + WB + 1);
    for (int j = 0; j < n; j++) { arf_set(CLIP_lo + j, X->lo + WB + 1 + j); arf_set(CLIP_hi + j, X->hi + WB + 1 + j); }
    return 1;
}

/* block evaluation after contraction (also proves E leaves when the
   contraction finds no bounded orbit) */
static int eval_contracted(int kind, int ell, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    int n = kind == NODE_E ? 1 : BP.m + ell;
    arf_t c1, d1, c0, d0;
    arf_init(c1); arf_init(d1); arf_init(c0); arf_init(d0);
    arf_set(c1, l1); arf_set(d1, h1); arf_set(c0, l0); arf_set(d0, h0);
    int r;
    if (!contract_orbit(n, c1, d1, c0, d0)) r = 1;
    else if (kind == NODE_E) r = 0;
    else {
        CLIP_n = n;
        SLOPE_AFF = 2;
        r = eval_B_slope2(ell, c1, d1, c0, d0);
        SLOPE_AFF = 1;
        CLIP_n = 0;
    }
    arf_clear(c1); arf_clear(d1); arf_clear(c0); arf_clear(d0);
    return r;
}

/* confirm a leaf, subdividing up to `levels` more levels.  The split
   follows the tree rule: depth d even halves x_0, odd halves x_{-1}.
   *used receives the deepest subdivision level used. */
static int confirm(int kind, int ell, int d, int levels, int lvl, int *used,
                   const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    int ok;
    if (kind == NODE_E) ok = eval_E(l1, h1, l0, h0) || eval_contracted(kind, ell, l1, h1, l0, h0);
    else ok = eval_B_slope2(ell, l1, h1, l0, h0) || eval_B_slope2a(ell, l1, h1, l0, h0) ||
              eval_B(ell, l1, h1, l0, h0) ||
              eval_B_aff(ell, l1, h1, l0, h0) || eval_E(l1, h1, l0, h0) ||
              eval_contracted(kind, ell, l1, h1, l0, h0);
    if (ok) { if (lvl > *used) *used = lvl; return 1; }
    if (lvl >= levels) return 0;
    arf_t mid;
    arf_init(mid);
    int r;
    if (d % 2 == 0) {
        arf_add(mid, l0, h0, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(mid, mid, -1);
        r = confirm(kind, ell, d + 1, levels, lvl + 1, used, l1, h1, l0, mid) &&
            confirm(kind, ell, d + 1, levels, lvl + 1, used, l1, h1, mid, h0);
    } else {
        arf_add(mid, l1, h1, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(mid, mid, -1);
        r = confirm(kind, ell, d + 1, levels, lvl + 1, used, l1, mid, l0, h0) &&
            confirm(kind, ell, d + 1, levels, lvl + 1, used, mid, h1, l0, h0);
    }
    arf_clear(mid);
    return r;
}

static int cmd_check(int argc, char **argv)
{
    if (argc != 3 && argc != 5) die2("usage: p2 check CERT [K N]");
    slong KK = 1, NN = 1;
    if (argc == 5 && (!get_si(&NN, argv[4], 1, 4096) || !get_si(&KK, argv[3], 1, NN))) die2("bad K N");
    double t0 = cpu_now();
    aff_scratch_init();
    cert_t C;
    cert_init(&C);
    refusal ref;
    if (!cert_parse(&C, argv[2], &ref)) die2("cannot read certificate");
    printf("# %s, FLINT %s, MPFR %s, precision %ld bits, subdivision up to 8 levels, arb balls only (contraction rules at %ld bits; fixed point F = %d unused here)",
           P2_VERSION, flint_version, mpfr_get_version(), (long)PREC, (long)PPREC, FXB);
    if (argc == 5) printf(", part K=%ld of N=%ld (leaf lines L with (L-9) mod N = K-1)", (long)KK, (long)NN);
    printf("\n");
    long ne = 0, nb = 0, nc = 0;
    for (long i = 0; i < C.nleaves; i++) {
        if (C.lkind[i] == NODE_E) ne++;
        else if (C.lkind[i] == NODE_B) nb++;
        else nc++;
    }
    printf("leaves %ld empty %ld block %ld core %ld\n", C.nleaves, ne, nb, nc);
    fflush(stdout);
    long k1 = 0, k2 = 0;
    long levhist[2][9] = { { 0 } };
    int maxlev = 0;
    long rej_line = 0;
    const char *rej_reason = NULL;
    int diag = getenv("P2DIAG") ? atoi(getenv("P2DIAG")) : 0;
    /* a header refusal comes before every leaf line */
    if (ref.line && ref.line <= 8) { rej_line = ref.line; rej_reason = ref.reason; }
    else {
        params_set(C.a, C.b);
        blockpar_set((int)C.m, C.g, C.sigma);
        int bits[100];
        int stack[200];
        int sp = 0;
        stack[sp++] = 0;
        arf_t l0, h0, l1, h1;
        arf_init(l0); arf_init(h0); arf_init(l1); arf_init(h1);
        for (long li = 0; li < C.nleaves; li++) {
            if (ref.line && 9 + li >= ref.line) break;
            int d = C.ldepth[li];
            int t = stack[--sp];
            if (t > 0) bits[t - 1] = 1;
            for (int k = t; k < d; k++) bits[k] = 0;
            for (int k = t + 1; k <= d; k++) stack[sp++] = k;
            int kind = C.lkind[li];
            if (kind == NODE_C || li % NN != KK - 1) continue;
            uint64_t i0 = 0, i1 = 0;
            int n0 = 0, n1 = 0;
            for (int k = 0; k < d; k++) {
                if (k % 2 == 0) { i0 = 2 * i0 + bits[k]; n0++; }
                else { i1 = 2 * i1 + bits[k]; n1++; }
            }
            cell_interval(l0, h0, C.rho, i0, n0);
            cell_interval(l1, h1, C.rho, i1, n1);
            int used = 0;
            if (confirm(kind, C.lell[li], d, 8, 0, &used, l1, h1, l0, h0)) {
                if (used == 0) k1++; else k2++;
                levhist[kind == NODE_E ? 0 : 1][used]++;
                if (used > maxlev) maxlev = used;
            } else {
                if (!rej_line) {
                    rej_line = 9 + li;
                    rej_reason = kind == NODE_E ? "empty" : "block";
                }
                if (diag <= 8) break;
                /* diagnosis only (environment P2DIAG=LEVELS): how many
                   levels the leaf needs; the verdict stays REJECT */
                int lv = 9;
                for (; lv <= diag; lv++) {
                    used = 0;
                    if (confirm(kind, C.lell[li], d, lv, 0, &used, l1, h1, l0, h0)) break;
                }
                printf("# diag line %ld %s %d %ld needs %s%d levels\n", 9 + li,
                       kind == NODE_E ? "E" : "B", d, kind == NODE_E ? 0L : (long)C.lell[li],
                       lv > diag ? "more than " : "", lv > diag ? diag : lv);
                fflush(stdout);
            }
        }
        arf_clear(l0); arf_clear(h0); arf_clear(l1); arf_clear(h1);
        if (!rej_line && ref.line) { rej_line = ref.line; rej_reason = ref.reason; }
    }
    for (int e = 0; e < 2; e++) {
        printf("# %s leaves confirmed by levels used:", e ? "B" : "E");
        for (int l = 0; l <= 8; l++) if (levhist[e][l]) printf(" %d:%ld", l, levhist[e][l]);
        printf("\n");
    }
    printf("confirmed_direct %ld confirmed_subdivided %ld max_levels %d\n", k1, k2, maxlev);
    if (rej_line) printf("REJECT %ld %s\n", rej_line, rej_reason);
    else printf("ACCEPT\n");
    printf("cpu_seconds %.3f\n", cpu_now() - t0);
    fflush(stdout);
    return rej_line ? 1 : 0;
}

/* ------------------------------------------------------------------ */
/* mkcert: a test certificate made with P2's own evaluation (test A3)
   p2 mkcert OUT AN AD BN BD RN RK M GN GD SN SD LMAX DMAX
             [XL XH YL YH DW]
   A node becomes E if eval_E proves it, else B l for the smallest
   l <= LMAX that eval_B proves (tried from depth BMIN = 12 on), else it is
   split while its depth is below DMAX (or below DW when it meets the
   window [XL,XH] x [YL,YH] of (x_{-1}, x_0)), else it becomes C.        */

static FILE *MK_out;
static long MK_n, MK_e, MK_b, MK_c;
static int MK_lmax, MK_dmax, MK_dw, MK_haswin;
static arf_t MK_win[4];
static char *MK_buf;
static size_t MK_len, MK_cap;

static void mk_emit(const char *s)
{
    size_t n = strlen(s);
    if (MK_len + n + 1 > MK_cap) {
        MK_cap = 2 * (MK_cap + n + 1024);
        MK_buf = realloc(MK_buf, MK_cap);
        if (!MK_buf) die2("out of memory");
    }
    memcpy(MK_buf + MK_len, s, n);
    MK_len += n;
}

static void mk_node(int d, const arf_t l1, const arf_t h1, const arf_t l0, const arf_t h0)
{
    char line[64];
    if (eval_E(l1, h1, l0, h0)) {
        snprintf(line, sizeof line, "E %d\n", d); mk_emit(line); MK_n++; MK_e++; return;
    }
    if (d >= 12)
        for (int ell = 1; ell <= MK_lmax; ell++)
            if (eval_B(ell, l1, h1, l0, h0)) {
                snprintf(line, sizeof line, "B %d %d\n", d, ell); mk_emit(line); MK_n++; MK_b++; return;
            }
    int lim = MK_dmax;
    if (MK_haswin && !(arf_cmp(h1, MK_win[0]) < 0 || arf_cmp(l1, MK_win[1]) > 0 ||
                       arf_cmp(h0, MK_win[2]) < 0 || arf_cmp(l0, MK_win[3]) > 0))
        lim = MK_dw;
    if (d >= lim) {
        snprintf(line, sizeof line, "C %d\n", d); mk_emit(line); MK_n++; MK_c++; return;
    }
    arf_t mid;
    arf_init(mid);
    if (d % 2 == 0) {
        arf_add(mid, l0, h0, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(mid, mid, -1);
        mk_node(d + 1, l1, h1, l0, mid);
        mk_node(d + 1, l1, h1, mid, h0);
    } else {
        arf_add(mid, l1, h1, ARF_PREC_EXACT, ARF_RND_DOWN);
        arf_mul_2exp_si(mid, mid, -1);
        mk_node(d + 1, l1, mid, l0, h0);
        mk_node(d + 1, mid, h1, l0, h0);
    }
    arf_clear(mid);
}

static int cmd_mkcert(int argc, char **argv)
{
    if (argc != 16 && argc != 21) die2("usage: p2 mkcert OUT AN AD BN BD RN RK M GN GD SN SD LMAX DMAX [XL XH YL YH DW]");
    aff_scratch_init();
    fmpq_t a, b, g, s;
    fmpq_init(a); fmpq_init(b); fmpq_init(g); fmpq_init(s);
    fmpz_t rn;
    fmpz_init(rn);
    slong rk, m, lmax, dmax, dw = 0;
    if (!get_q(a, argv, 3) || !get_q(b, argv, 5) || !params_valid(a, b)) die2("bad a, b");
    if (!parse_int_strict(rn, argv[7]) || !get_si(&rk, argv[8], -1000, 1000)) die2("bad root");
    if (!rho_ge_R(a, b, rn, rk)) die2("root below R");
    if (!get_si(&m, argv[9], 1, 1000) || !get_q(g, argv, 10) || !get_q(s, argv, 12)) die2("bad m, g, sigma");
    if (!get_si(&lmax, argv[14], 1, 1000) || !get_si(&dmax, argv[15], 0, 96)) die2("bad LMAX, DMAX");
    MK_haswin = 0;
    if (argc == 21) {
        MK_haswin = 1;
        for (int i = 0; i < 4; i++) {
            fmpq_t q; fmpq_init(q);
            if (!parse_rat(q, argv[16 + i])) die2("bad window");
            arf_init(MK_win[i]);
            arb_set_fmpq(T1, q, PREC);
            if (i % 2 == 0) arb_get_lbound_arf(MK_win[i], T1, PREC); else arb_get_ubound_arf(MK_win[i], T1, PREC);
            fmpq_clear(q);
        }
        if (!get_si(&dw, argv[20], 0, 96)) die2("bad DW");
    }
    params_set(a, b);
    blockpar_set((int)m, g, s);
    MK_lmax = (int)lmax; MK_dmax = (int)dmax; MK_dw = (int)dw;
    arf_t rho, nrho;
    arf_init(rho); arf_init(nrho);
    arf_set_fmpz(rho, rn);
    arf_mul_2exp_si(rho, rho, -rk);
    arf_neg(nrho, rho);
    double t0 = cpu_now();
    mk_node(0, nrho, rho, nrho, rho);
    MK_out = fopen(argv[2], "w");
    if (!MK_out) die2("cannot open OUT");
    fprintf(MK_out, "henon-tree 1\na %s %s\nb %s %s\nroot %s %s\nm %s\ng %s %s\nsigma %s %s\nleaves %ld\n",
            argv[3], argv[4], argv[5], argv[6], argv[7], argv[8], argv[9], argv[10], argv[11],
            argv[12], argv[13], MK_n);
    fwrite(MK_buf, 1, MK_len, MK_out);
    fprintf(MK_out, "end\n");
    fclose(MK_out);
    printf("mkcert leaves %ld empty %ld block %ld core %ld cpu_seconds %.3f\n", MK_n, MK_e, MK_b, MK_c, cpu_now() - t0);
    return 0;
}

/* ------------------------------------------------------------------ */
/* pointblock: for A3, decide on small boxes of (x_{-1}, x_0)
   p2 pointblock AN AD BN BD M GN GD SN SD ELL X1LO X1HI X0LO X0HI
   (bounds as C99 hexadecimal doubles).  Prints "fails" when the block
   condition with this ell provably fails at every point of the box,
   "holds" when eval_B proves it, else "unknown".                        */
static int cmd_pointblock(int argc, char **argv)
{
    if (argc != 16) die2("usage: p2 pointblock AN AD BN BD M GN GD SN SD ELL X1LO X1HI X0LO X0HI");
    aff_scratch_init();
    fmpq_t a, b, g, s;
    fmpq_init(a); fmpq_init(b); fmpq_init(g); fmpq_init(s);
    slong m, ell;
    if (!get_q(a, argv, 2) || !get_q(b, argv, 4) || !params_valid(a, b)) die2("bad a, b");
    if (!get_si(&m, argv[6], 1, 1000) || !get_q(g, argv, 7) || !get_q(s, argv, 9) || !get_si(&ell, argv[11], 1, 1000))
        die2("bad m, g, sigma, ell");
    params_set(a, b);
    blockpar_set((int)m, g, s);
    arf_t v[4];
    for (int i = 0; i < 4; i++) {
        char *end;
        double x = strtod(argv[12 + i], &end);
        if (*end) die2("bad bound");
        arf_init(v[i]);
        arf_set_d(v[i], x);
    }
    if (eval_B_fails((int)ell, v[0], v[1], v[2], v[3])) printf("fails\n");
    else if (eval_B((int)ell, v[0], v[1], v[2], v[3])) printf("holds\n");
    else printf("unknown\n");
    return 0;
}

/* ------------------------------------------------------------------ */


/* ------------------------------------------------------------------ */
/* arithtest: tests A7 and A8 of addendum 4 for the fixed-point rules
   p2 arithtest A7 N SEED
   p2 arithtest A8 N SEED AN AD BN BD
   Every check is exact, in fmpq.                                      */

static flint_rand_t RS;
static uint64_t rnd64(void) { return (uint64_t)n_randlimb(RS); }
static uint64_t rndn(uint64_t n) { return n ? rnd64() % n : 0; }   /* 0 .. n-1 */

static void fxq(fmpq_t q, int64_t v) { fmpq_set_si(q, v, 1); fmpq_div_2exp(q, q, FXB); }

/* a random width of 2^(56-j) .. 2^(57-j) - 1 units, j in [jmin, jmax] */
static int64_t rnd_width(int jmin, int jmax)
{
    int j = jmin + (int)rndn(jmax - jmin + 1);
    int64_t w = (int64_t)1 << (FXB - j);
    return w + (int64_t)rndn((uint64_t)w);
}
/* a random interval within about [-M, M] (M in units), of the kinds the
   addendum asks for: points, an endpoint 0, containing 0, general */
static void rnd_interval(int64_t *lo, int64_t *hi, int64_t M, int jmin, int jmax)
{
    int t = (int)rndn(6);
    int64_t c = (int64_t)rndn(2 * (uint64_t)M + 1) - M;
    int64_t w = rnd_width(jmin, jmax);
    switch (t) {
    case 0: *lo = *hi = c; break;
    case 1: *lo = 0; *hi = w; break;
    case 2: *lo = -w; *hi = 0; break;
    case 3: *lo = -(int64_t)rndn((uint64_t)w + 1); *hi = *lo + w; break;
    default: *lo = c; *hi = c + w; break;
    }
}
/* a random rational point of [lo, hi] (units): an endpoint, or
   lo + (hi - lo) r / D */
static void rnd_point(fmpq_t x, int64_t lo, int64_t hi)
{
    int t = (int)rndn(8);
    if (t == 0) { fxq(x, lo); return; }
    if (t == 1) { fxq(x, hi); return; }
    uint64_t D = 1 + rndn((uint64_t)1 << 20), r = rndn(D + 1);
    fmpq_t u;
    fmpq_init(u);
    fxq(x, hi - lo);
    fmpq_set_ui(u, r, D);
    fmpq_mul(x, x, u);
    fxq(u, lo);
    fmpq_add(x, x, u);
    fmpq_clear(u);
}
static int in_fx(const fmpq_t x, int64_t lo, int64_t hi)
{
    fmpq_t q;
    fmpq_init(q);
    fxq(q, lo);
    int ok = fmpq_cmp(q, x) <= 0;
    fxq(q, hi);
    ok = ok && fmpq_cmp(x, q) <= 0;
    fmpq_clear(q);
    return ok;
}

/* p2 contracttest AN AD BN BD OUT N SEED [CERT [K NN]] (test A11 of
   addendum 8).  For every Z line of OUT (a box holding exactly one zero)
   N boxes containing it: each chosen coordinate widened on each side by a
   random fraction f of its distance to -R+ or R+, in four mixes taken in
   turn: (0) every coordinate, f = U 10^-u, u uniform in [2, 14] (a
   little); (1) one to three random coordinates, f = U (a lot); (2) only
   the face x_0, x_{p-1}, f = U 10^-u, u uniform in [0, 12]; (3) every
   coordinate but the face, the same; U uniform in [0, 1).  To each box
   exactly what the 1.3 search applies to a node: F2 on every index, then
   node_contract, with the cut to the CORE hull when CERT is given (and
   the part K of NN).  The result must not be empty and must meet the Z
   box; Krawczyk on their intersection is counted (UNIQUE: the zero proved
   still there) and must never prove it empty. */
static double rnd_unit(void) { return (double)(rnd64() >> 11) * 0x1p-53; }
static int cmd_contracttest(int argc, char **argv)
{
    if (argc != 9 && argc != 10 && argc != 12) die2("usage: p2 contracttest AN AD BN BD OUT N SEED [CERT [K NN]]");
    fmpq_t a, b;
    fmpq_init(a); fmpq_init(b);
    char *tk[4] = { argv[2], argv[3], argv[4], argv[5] };
    if (!get_q(a, tk, 0) || !get_q(b, tk, 2)) die2("bad parameters");
    if (!params_valid(a, b)) die2("need a > 0 and 0 < b < 1");
    long N = atol(argv[7]);
    ulong seed = strtoul(argv[8], NULL, 10);
    flint_rand_init(RS);
    flint_rand_set_seed(RS, seed, seed ^ 0x9e3779b97f4a7c15UL);
    params_init();
    params_set(a, b);
    int hull = 0;
    cert_t C;
    if (argc >= 10) {
        cert_init(&C);
        refusal ref;
        if (!cert_parse(&C, argv[9], &ref)) die2("cannot read certificate");
        if (ref.line) die2("certificate is malformed");
        if (!fmpq_equal(C.a, a) || !fmpq_equal(C.b, b)) die2("certificate parameters differ from the command line");
        if (argc == 12) {
            slong K, NN;
            if (!get_si(&NN, argv[11], 1, 4096) || !get_si(&K, argv[10], 1, NN)) die2("bad K N");
            CORE_LO = (long)(((__int128)(K - 1) * C.nleaves) / NN);
            CORE_HI = (long)(((__int128)K * C.nleaves) / NN);
        }
        cert_build_tree(&C);
        DC = &C;
        if (!cu_setup(&C)) die2("certificate too deep for the CORE hull");
        hull = 1;
    }
    FILE *f = fopen(argv[6], "r");
    if (!f) die2("cannot open OUT");
    printf("# %s, FLINT %s, contracttest (A11) %s N %ld seed %lu%s, %s\n",
           P2_VERSION, flint_version, argv[6], N, (unsigned long)seed,
           hull ? ", with the cut to the CORE hull" : "", prop_note());
    char *line = NULL;
    size_t cap = 0;
    long fails_all = 0, nz_all = 0;
    long nz[MAXP + 1], boxes[MAXP + 1], fails[MAXP + 1], uniq[MAXP + 1], inc[MAXP + 1], empty_in[MAXP + 1];
    memset(nz, 0, sizeof nz); memset(boxes, 0, sizeof boxes); memset(fails, 0, sizeof fails);
    memset(uniq, 0, sizeof uniq); memset(inc, 0, sizeof inc); memset(empty_in, 0, sizeof empty_in);
    double lo[MAXP], hi[MAXP], zl[MAXP], zh[MAXP], R = arf_get_d(Rup, ARF_RND_DOWN);
    int pcur = -1;
    while (next_line(f, &line, &cap) > 0) {
        char *tok[2 * MAXP + 8];
        int n = tokens(line, tok, 2 * MAXP + 8);
        if (n < 5 || strcmp(tok[0], "Z") != 0) continue;
        int p = atoi(tok[1]);
        if (p < 1 || p > MAXP || n != 5 + 2 * p) die2("bad Z line");
        for (int k = 0; k < p; k++) { zl[k] = strtod(tok[5 + 2 * k], NULL); zh[k] = strtod(tok[6 + 2 * k], NULL); }
        if (p != pcur) { PREC = p <= 32 ? 128 : 4 * p; params_set(a, b); pcur = p; }
        nz[p]++; nz_all++;
        box_t X, W;
        box_init(X, p); box_init(W, p);
        for (long t = 0; t < N; t++) {
            int mix = (int)(t % 4);
            int pick[MAXP];
            memset(pick, 0, sizeof pick);
            if (mix == 0) for (int k = 0; k < p; k++) pick[k] = 1;
            else if (mix == 1) { int c = 1 + (int)rndn(3); for (int i = 0; i < c; i++) pick[rndn(p)] = 1; }
            else if (mix == 2) { pick[0] = 1; pick[p - 1] = 1; }
            else for (int k = 1; k < p - 1; k++) pick[k] = 1;
            for (int k = 0; k < p; k++) {
                lo[k] = zl[k]; hi[k] = zh[k];
                if (!pick[k]) continue;
                double fl, fh;
                if (mix == 1) { fl = rnd_unit(); fh = rnd_unit(); }
                else {
                    double ul = mix == 0 ? 2 + 12 * rnd_unit() : 12 * rnd_unit();
                    double uh = mix == 0 ? 2 + 12 * rnd_unit() : 12 * rnd_unit();
                    fl = rnd_unit() * pow(10, -ul); fh = rnd_unit() * pow(10, -uh);
                }
                double nl = zl[k] - fl * (zl[k] + R), nh = zh[k] + fh * (R - zh[k]);
                if (nl < lo[k]) lo[k] = nl;
                if (nh > hi[k]) hi[k] = nh;
            }
            box_from_d(X, lo, hi);
            int ok = 1;
            for (int k = 0; k < p && ok; k++) ok = isect(X->lo + k, X->hi + k, Rneg, Rup);
            if (ok) ok = propagate(X, NULL, -1);
            if (ok) ok = node_contract(X, hull);
            boxes[p]++;
            if (!ok) { fails[p]++; printf("FAIL empty: p %d Z line %ld, box %ld, mix %d\n", p, nz[p], t, mix); continue; }
            box_from_d(W, zl, zh);
            int meet = 1;
            for (int k = 0; k < p && meet; k++) meet = isect(W->lo + k, W->hi + k, X->lo + k, X->hi + k);
            if (!meet) { fails[p]++; printf("FAIL misses the Z box: p %d Z line %ld, box %ld, mix %d\n", p, nz[p], t, mix); continue; }
            int r = krawczyk(W);
            if (r == K_UNIQUE) uniq[p]++;
            else if (r == K_EMPTY) { fails[p]++; empty_in[p]++; printf("FAIL Krawczyk proves no zero left: p %d Z line %ld, box %ld, mix %d\n", p, nz[p], t, mix); }
            else inc[p]++;
        }
        box_clear(X); box_clear(W);
    }
    free(line);
    fclose(f);
    for (int p = 1; p <= MAXP; p++) {
        if (!nz[p]) continue;
        fails_all += fails[p];
        printf("contracttest p %d zeros %ld boxes %ld failures %ld (Krawczyk: zero proved still there %ld, inconclusive %ld)\n",
               p, nz[p], boxes[p], fails[p], uniq[p], inc[p]);
    }
    printf("contracttest zeros %ld failures %ld %s\n", nz_all, fails_all, fails_all || nz_all == 0 ? "FAIL" : "PASS");
    return fails_all || nz_all == 0 ? 1 : 0;
}

static int cmd_arithtest(int argc, char **argv)
{
    if (argc < 5) die2("usage: p2 arithtest A7|A8 N SEED [AN AD BN BD]");
    long N = atol(argv[3]);
    ulong seed = strtoul(argv[4], NULL, 10);
    flint_rand_init(RS);
    flint_rand_set_seed(RS, seed, seed ^ 0x9e3779b97f4a7c15UL);
    params_init();
    printf("# %s, FLINT %s, fixed point FXB = %d fraction bits, arithtest %s N %ld seed %lu\n",
           P2_VERSION, flint_version, FXB, argv[2], N, (unsigned long)seed);
    fmpq_t x, y, z, u, a, b;
    fmpq_init(x); fmpq_init(y); fmpq_init(z); fmpq_init(u); fmpq_init(a); fmpq_init(b);
    long fails_total = 0;
    const int64_t M4 = (int64_t)4 << FXB;    /* operands up to 4 in size */
    if (strcmp(argv[2], "A7") == 0) {
        fmpq_t aq, bq;
        fmpq_init(aq); fmpq_init(bq);
        fmpq_set_si(aq, 7, 5); fmpq_set_si(bq, 3, 10);
        params_set(aq, bq);
        const char *names[] = { "sum", "difference", "square", "product_by_a", "product_by_b",
                                "quotient_by_a", "quotient_by_b", "square_root", "intersection" };
        for (int op = 0; op < 9; op++) {
            long pts = 0, fails = 0;
            for (long c = 0; c < N; c++) {
                int64_t xl, xh, yl, yh, rl = 0, rh = 0;
                rnd_interval(&xl, &xh, M4, 0, FXB);
                rnd_interval(&yl, &yh, M4, 0, FXB);
                int empty = 0;
                const int64_t *C = NULL;
                switch (op) {
                case 0: rl = xl + yl; rh = xh + yh; break;
                case 1: rl = xl - yh; rh = xh - yl; break;
                case 2: fx_sq(&rl, &rh, xl, xh); break;
                case 3: C = FA; break;
                case 4: C = FB; break;
                case 5: C = FIA; break;
                case 6: C = FIB; break;
                case 7:
                    if (xl < 0) xl = -xl;
                    if (xh < 0) xh = -xh;
                    if (xl > xh) { int64_t t = xl; xl = xh; xh = t; }
                    rl = xl > 0 ? fx_sqrt_dn(xl) : 0; rh = fx_sqrt_up(xh);
                    break;
                case 8: rl = xl; rh = xh; empty = !fx_isect(&rl, &rh, yl, yh); break;
                }
                if (C) { rl = fx_cmul_dn(C, xl); rh = fx_cmul_up(C, xh); }
                if (op == 7) {
                    /* lo >= 0, lo^2 <= x <= hi^2 at the endpoints */
                    fxq(u, rl); fmpq_mul(u, u, u); fxq(z, xl);
                    if (rl < 0 || fmpq_cmp(u, z) > 0) fails++;
                    fxq(u, rh); fmpq_mul(u, u, u); fxq(z, xh);
                    if (fmpq_cmp(z, u) > 0) fails++;
                }
                for (int t = 0; t < 4; t++) {
                    rnd_point(x, xl, xh);
                    rnd_point(y, yl, yh);
                    pts++;
                    switch (op) {
                    case 0: fmpq_add(z, x, y); break;
                    case 1: fmpq_sub(z, x, y); break;
                    case 2: fmpq_mul(z, x, x); break;
                    case 3: fmpq_mul(z, x, aq); break;
                    case 4: fmpq_mul(z, x, bq); break;
                    case 5: fmpq_div(z, x, aq); break;
                    case 6: fmpq_div(z, x, bq); break;
                    case 7: break;
                    case 8: break;
                    }
                    if (op == 7) {
                        /* lo^2 <= x <= hi^2 at the point */
                        fxq(u, rl); fmpq_mul(u, u, u);
                        if (fmpq_cmp(u, x) > 0) fails++;
                        fxq(u, rh); fmpq_mul(u, u, u);
                        if (fmpq_cmp(x, u) > 0) fails++;
                    } else if (op == 8) {
                        /* a point of both intervals lies in the result */
                        if (in_fx(x, yl, yh)) { if (empty || !in_fx(x, rl, rh)) fails++; }
                        if (in_fx(y, xl, xh)) { if (empty || !in_fx(y, rl, rh)) fails++; }
                    } else if (!in_fx(z, rl, rh)) fails++;
                }
            }
            printf("A7 %s intervals %ld points %ld failures %ld\n", names[op], N, pts, fails);
            fails_total += fails;
        }
        /* edge operands: every pair of endpoints from E (|v| in 0, 1,
           VMAX - 1, VMAX, both signs), every op, endpoints and midpoints */
        {
            const int64_t E[7] = { -FX_VMAX, -(FX_VMAX - 1), -1, 0, 1, FX_VMAX - 1, FX_VMAX };
            long cases = 0, fails = 0;
            for (int i1 = 0; i1 < 7; i1++) for (int i2 = i1; i2 < 7; i2++)
            for (int j1 = 0; j1 < 7; j1++) for (int j2 = j1; j2 < 7; j2++) {
                int64_t xl = E[i1], xh = E[i2], yl = E[j1], yh = E[j2];
                for (int op = 0; op < 9; op++) {
                    int64_t rl = 0, rh = 0;
                    int empty = 0;
                    const int64_t *C = NULL;
                    fmpq_t K;
                    fmpq_init(K);
                    switch (op) {
                    case 0: rl = xl + yl; rh = xh + yh; break;
                    case 1: rl = xl - yh; rh = xh - yl; break;
                    case 2: fx_sq(&rl, &rh, xl, xh); break;
                    case 3: C = FA; fmpq_set(K, aq); break;
                    case 4: C = FB; fmpq_set(K, bq); break;
                    case 5: C = FIA; fmpq_inv(K, aq); break;
                    case 6: C = FIB; fmpq_inv(K, bq); break;
                    case 7: break;
                    case 8: rl = xl; rh = xh; empty = !fx_isect(&rl, &rh, yl, yh); break;
                    }
                    if (C) { rl = fx_cmul_dn(C, xl); rh = fx_cmul_up(C, xh); }
                    int64_t sl = 0, sh = 0;
                    if (op == 7) {           /* square root of [|.|] up to 20 */
                        sl = xl < 0 ? -xl : xl; sh = (yh < 0 ? -yh : yh) * 10;
                        if (sl > sh) { int64_t t = sl; sl = sh; sh = t; }
                        rl = sl > 0 ? fx_sqrt_dn(sl) : 0; rh = fx_sqrt_up(sh);
                    }
                    for (int t = 0; t < 5; t++) {
                        cases++;
                        int64_t px = t == 0 ? xl : t == 1 ? xh : xl + (xh - xl) / 2;
                        int64_t py = t == 2 ? yl : t == 3 ? yh : yl + (yh - yl) / 2;
                        fxq(x, px); fxq(y, py);
                        if (t == 4) { rnd_point(x, xl, xh); rnd_point(y, yl, yh); }
                        int bad = 0;
                        switch (op) {
                        case 0: fmpq_add(z, x, y); bad = !in_fx(z, rl, rh); break;
                        case 1: fmpq_sub(z, x, y); bad = !in_fx(z, rl, rh); break;
                        case 2: fmpq_mul(z, x, x); bad = !in_fx(z, rl, rh); break;
                        case 3: case 4: fmpq_mul(z, x, K); bad = !in_fx(z, rl, rh); break;
                        case 5: case 6: fmpq_mul(z, x, K); bad = !in_fx(z, rl, rh); break;
                        case 7:
                            rnd_point(z, sl, sh);
                            fxq(u, rl); fmpq_mul(u, u, u);
                            bad = rl < 0 || fmpq_cmp(u, z) > 0;
                            fxq(u, rh); fmpq_mul(u, u, u);
                            bad = bad || fmpq_cmp(z, u) > 0;
                            break;
                        case 8:
                            if (in_fx(x, yl, yh) && (empty || !in_fx(x, rl, rh))) bad = 1;
                            if (in_fx(y, xl, xh) && (empty || !in_fx(y, rl, rh))) bad = 1;
                            break;
                        }
                        if (bad) fails++;
                    }
                    fmpq_clear(K);
                }
            }
            printf("A7 edge_operands cases %ld failures %ld\n", cases, fails);
            fails_total += fails;
        }
        /* conversions: arf -> lower and upper endpoint -> arf, and refusal
           outside [-2, 2] */
        {
            long cases = 0, fails = 0, refused = 0;
            arf_t r, t2;
            arf_init(r); arf_init(t2);
            for (long c = 0; c < N; c++) {
                int kind = (int)rndn(4);
                if (kind == 0) {             /* random, many bits, in [-2, 2] */
                    arf_randtest(r, RS, 2 + (slong)rndn(200), 3);
                    if (arf_cmpabs_2exp_si(r, 1) > 0) arf_mul_2exp_si(r, r, -3);
                } else if (kind == 1) {      /* exactly representable */
                    arf_set_si(r, (slong)rndn(2 * (uint64_t)FX_VMAX + 1) - FX_VMAX);
                    arf_mul_2exp_si(r, r, -FXB);
                } else if (kind == 2) {      /* just outside: +-(2 + 2^-k) */
                    arf_one(r); arf_mul_2exp_si(r, r, -(slong)(1 + rndn(120)));
                    arf_add_ui(r, r, 2, ARF_PREC_EXACT, ARF_RND_DOWN);
                    if (rndn(2)) arf_neg(r, r);
                } else {                     /* exactly +-2, or far out */
                    if (rndn(2)) arf_set_si(r, rndn(2) ? 2 : -2);
                    else { arf_set_si(r, 1 + (slong)rndn(1000)); arf_mul_2exp_si(r, r, 2 + (slong)rndn(60)); }
                }
                cases++;
                int64_t lo, hi;
                int okl = fx_from_arf(&lo, r, ARF_RND_FLOOR), okh = fx_from_arf(&hi, r, ARF_RND_CEIL);
                int inside = arf_cmpabs_2exp_si(r, 1) <= 0;
                if (okl != inside || okh != inside) { fails++; continue; }
                if (!inside) { refused++; continue; }
                arf_get_fmpq(x, r);
                if (!in_fx(x, lo, hi) || hi - lo > 1 || lo < -FX_VMAX || hi > FX_VMAX) fails++;
                fx_to_arf(t2, lo); arf_get_fmpq(y, t2); fxq(z, lo);
                if (!fmpq_equal(y, z)) fails++;
                fx_to_arf(t2, hi); arf_get_fmpq(y, t2); fxq(z, hi);
                if (!fmpq_equal(y, z)) fails++;
            }
            arf_clear(r); arf_clear(t2);
            printf("A7 conversion cases %ld refused_outside %ld failures %ld\n", cases, refused, fails);
            fails_total += fails;
        }
        fmpq_clear(aq); fmpq_clear(bq);
    } else if (strcmp(argv[2], "A8") == 0) {
        if (argc != 9) die2("A8 needs AN AD BN BD");
        fmpq_t aq, bq;
        fmpq_init(aq); fmpq_init(bq);
        {
            fmpz_t n1, d1;
            fmpz_init(n1); fmpz_init(d1);
            if (!parse_int_strict(n1, argv[5]) || !parse_int_strict(d1, argv[6])) die2("bad a");
            fmpq_set_fmpz_frac(aq, n1, d1);
            if (!parse_int_strict(n1, argv[7]) || !parse_int_strict(d1, argv[8])) die2("bad b");
            fmpq_set_fmpz_frac(bq, n1, d1);
            fmpz_clear(n1); fmpz_clear(d1);
        }
        params_set(aq, bq);
        printf("# a = "); fmpq_print(aq); printf(", b = "); fmpq_print(bq); printf("\n");
        const int64_t MR = (int64_t)((double)FX_ONE * 1.45);
        const char *names[] = { "forward", "backward", "square_root" };
        for (int rule = 0; rule < 3; rule++) {
            long kept = 0, tried = 0, fails = 0;
            while (kept < N && tried < 50 * N) {
                tried++;
                int64_t L[3], H[3];
                /* sides at random: lengths 1 .. 1e-12 within [-1.45, 1.45];
                   one case in 8 the root side [-3/2, 3/2]; one in 8 a side
                   touching a face of the root square; one in 8 a side up to
                   [-2, 2] (as large as a rule can be handed) */
                const int64_t H32 = 3 * (FX_ONE / 2);
                for (int i = 0; i < 3; i++) {
                    int kind = (int)rndn(8);
                    int64_t c = (int64_t)rndn(2 * (uint64_t)MR + 1) - MR;
                    int64_t w = rnd_width(0, 40);
                    L[i] = c - w / 2; H[i] = L[i] + w;
                    if (kind == 1) { L[i] = -H32; H[i] = H32; }
                    else if (kind == 2) { if (rndn(2)) { H[i] = H32; L[i] = H32 - w; } else { L[i] = -H32; H[i] = -H32 + w; } }
                    else if (kind == 3) { L[i] = -(int64_t)rndn((uint64_t)FX_VMAX + 1); H[i] = (int64_t)rndn((uint64_t)FX_VMAX + 1); }
                }
                /* the point: two coordinates in the box, the third exact */
                fmpq_t P[3];
                for (int i = 0; i < 3; i++) fmpq_init(P[i]);
                int solve = rule == 0 ? 2 : rule == 1 ? 0 : (rndn(2) ? 2 : 0);
                for (int i = 0; i < 3; i++) if (i != solve) rnd_point(P[i], L[i], H[i]);
                if (solve == 2) {          /* w = 1 - a v^2 + b u */
                    fmpq_mul(z, P[1], P[1]); fmpq_mul(z, z, aq);
                    fmpq_mul(u, P[0], bq); fmpq_sub(u, u, z); fmpq_add_si(P[2], u, 1);
                } else {                   /* u = (w - 1 + a v^2) / b */
                    fmpq_mul(z, P[1], P[1]); fmpq_mul(z, z, aq);
                    fmpq_add(u, P[2], z); fmpq_sub_si(u, u, 1); fmpq_div(P[0], u, bq);
                }
                /* the third side: random, and in a quarter of the cases moved
                   to contain the point (else almost no case is kept) */
                if (rndn(4) != 0) {
                    fmpq_mul_2exp(u, P[solve], FXB);
                    fmpz_t f;
                    fmpz_init(f);
                    fmpz_fdiv_q(f, fmpq_numref(u), fmpq_denref(u));
                    if (fmpz_fits_si(f)) {
                        int64_t w = H[solve] - L[solve];
                        int64_t c = fmpz_get_si(f);
                        int64_t off = (int64_t)rndn((uint64_t)w + 1);
                        L[solve] = c - off; H[solve] = L[solve] + w;
                        if (rndn(8) == 0) L[solve] = c;          /* on a face */
                        if (L[solve] < -FX_VMAX) L[solve] = -FX_VMAX;
                        if (H[solve] > FX_VMAX) H[solve] = FX_VMAX;
                    }
                    fmpz_clear(f);
                }
                if (L[solve] <= H[solve] && in_fx(P[solve], L[solve], H[solve])) {
                    kept++;
                    int64_t s1, s2;
                    int ok;
                    fx_sq(&s1, &s2, L[1], H[1]);
                    if (rule == 0) ok = fx_rule_fwd(L + 0, H + 0, s1, s2, L + 2, H + 2);
                    else if (rule == 1) ok = fx_rule_bwd(L + 0, H + 0, s1, s2, L + 2, H + 2);
                    else ok = fx_rule_sq(L + 0, H + 0, L + 1, H + 1, L + 2, H + 2);
                    if (!ok) fails++;
                    else for (int i = 0; i < 3; i++) if (!in_fx(P[i], L[i], H[i])) { fails++; break; }
                }
                for (int i = 0; i < 3; i++) fmpq_clear(P[i]);
            }
            printf("A8 %s cases_kept %ld tried %ld failures %ld\n", names[rule], kept, tried, fails);
            if (kept < N) fails++;
            fails_total += fails;
        }
        /* boxes beyond the range: the fixed-point propagation refuses them
           (returns -1, box unchanged), so the arb rules decide */
        {
            long cases = 0, fails = 0;
            box_t X, Y;
            box_init(X, 3); box_init(Y, 3);
            for (long c = 0; c < N / 10 + 1; c++) {
                for (int k = 0; k < 3; k++) {
                    arf_set_si(X->lo + k, -1); arf_set_si(X->hi + k, 1);
                }
                int k = (int)rndn(3);
                arf_one(X->hi + k); arf_mul_2exp_si(X->hi + k, X->hi + k, -(slong)(1 + rndn(100)));
                arf_add_ui(X->hi + k, X->hi + k, 2, ARF_PREC_EXACT, ARF_RND_DOWN);
                if (rndn(2)) { arf_neg(X->lo + k, X->hi + k); arf_set_si(X->hi + k, 1); }
                box_set(Y, X);
                cases++;
                int r = propagate_fx(Y, NULL, -1);
                int same = 1;
                for (int j = 0; j < 3; j++) same = same && arf_equal(X->lo + j, Y->lo + j) && arf_equal(X->hi + j, Y->hi + j);
                if (r != -1 || !same) fails++;
            }
            box_clear(X); box_clear(Y);
            printf("A8 beyond_range boxes %ld failures %ld\n", cases, fails);
            fails_total += fails;
        }
        fmpq_clear(aq); fmpq_clear(bq);
    } else die2("A7 or A8");
    printf("%s %s\n", argv[2], fails_total ? "FAIL" : "PASS");
    fmpq_clear(x); fmpq_clear(y); fmpq_clear(z); fmpq_clear(u); fmpq_clear(a); fmpq_clear(b);
    flint_rand_clear(RS);
    return fails_total ? 1 : 0;
}

int main(int argc, char **argv)
{
    params_init();
    scratch_init();
    prop_init();
    if (argc >= 2 && strcmp(argv[1], "search") == 0) return cmd_search(argc, argv);
    if (argc >= 2 && strcmp(argv[1], "check") == 0) return cmd_check(argc, argv);
    if (argc >= 2 && strcmp(argv[1], "mkcert") == 0) return cmd_mkcert(argc, argv);
    if (argc >= 2 && strcmp(argv[1], "pointblock") == 0) return cmd_pointblock(argc, argv);
    if (argc >= 2 && strcmp(argv[1], "arithtest") == 0) return cmd_arithtest(argc, argv);
    if (argc >= 2 && strcmp(argv[1], "contracttest") == 0) return cmd_contracttest(argc, argv);
    fprintf(stderr, "usage: p2 search ... | p2 check CERT | p2 mkcert ... | p2 pointblock ...\n");
    return 2;
}
