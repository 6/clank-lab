/* Plus modular symbols of 11a1 from the Manin-symbol table of msym11.py (independent of PARI).
 *   msym11 lam  M OUT      write int32 lambda(a/M), a=0..M-1 (0 when gcd(a,M)>1) to OUT
 *   msym11 tame Q R        Q prime: print the least primitive root g, a_Q, #E(F_Q), then
 *                          S[k] = sum_{j = k mod R} lambda(g^j/Q), k=0..R-1 (R | Q-1)
 * lambda(a/M) = 10 Re<a/M>/Omega^+ ; reads msym11_table.txt from the current directory. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 11
static long phi[N + 1];
static int inv11[N];
static inline int idx(long c, long d) {
  c %= N; if (c < 0) c += N; d %= N; if (d < 0) d += N;
  if (d) return (int)(c * inv11[d] % N);
  return N;
}
static long lam(long a, long m) {          /* 0 < a < m, gcd(a,m)=1 */
  long num = a, den = m, q2 = 1, q1 = 0, s = 0; int k = 0;
  while (den) {
    long ak = num / den, t = num - ak * den; num = den; den = t;
    long q0 = ((ak % N) * q1 + q2) % N;    /* q_k mod N */
    long sg = (k % 2 == 0) ? -1 : 1;       /* (-1)^(k-1) */
    s += phi[idx(q0, sg * q1)];
    q2 = q1; q1 = q0; k++;
  }
  return s;
}
static long gcdl(long a, long b) { while (b) { long t = a % b; a = b; b = t; } return a; }
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (unsigned __int128)a * b % m; }
static uint64_t powmod(uint64_t b, uint64_t e, uint64_t m) {
  uint64_t r = 1 % m; b %= m;
  while (e) { if (e & 1) r = mulmod(r, b, m); b = mulmod(b, b, m); e >>= 1; }
  return r;
}
int main(int argc, char **argv) {
  FILE *f = fopen("msym11_table.txt", "r");
  if (!f) { perror("msym11_table.txt"); return 2; }
  for (int i = 0; i <= N; i++) if (fscanf(f, "%ld", &phi[i]) != 1) return 2;
  fclose(f);
  for (int d = 1; d < N; d++) for (int e = 1; e < N; e++) if (d * e % N == 1) inv11[d] = e;
  if (argc == 4 && !strcmp(argv[1], "lam")) {
    long m = atol(argv[2]);
    int32_t *buf = calloc(m, sizeof(int32_t));
    for (long a = 1; a < m; a++) if (gcdl(a, m) == 1) buf[a] = (int32_t)lam(a, m);
    FILE *o = fopen(argv[3], "wb"); fwrite(buf, sizeof(int32_t), m, o); fclose(o);
    return 0;
  }
  if (argc == 4 && !strcmp(argv[1], "tame")) {
    long q = atol(argv[2]), r = atol(argv[3]);
    if ((q - 1) % r) return 3;
    /* least primitive root */
    long fac[64]; int nf = 0; long n = q - 1;
    for (long p = 2; p * p <= n; p++) if (n % p == 0) { fac[nf++] = p; while (n % p == 0) n /= p; }
    if (n > 1) fac[nf++] = n;
    long g = 2;
    for (;; g++) { int ok = 1; for (int i = 0; i < nf; i++) if (powmod(g, (q - 1) / fac[i], q) == 1) { ok = 0; break; } if (ok) break; }
    /* a_q by point counting: y^2+y = x^3-x^2-10x-20  <=>  (2y+1)^2 = 4f(x)+1 */
    long sum = 0;
    for (long x = 0; x < q; x++) {
      long v = ((4 * (((mulmod(mulmod(x, x, q), x, q) + q - mulmod(x, x, q) + q - (10 * x) % q + q - 20 % q) % q)) + 1) % q);
      if (v == 0) continue;
      sum += (powmod(v, (q - 1) / 2, q) == 1) ? 1 : -1;
    }
    long card = q + 1 + sum, aq = q + 1 - card;   /* #E = 1 (inf) + sum_x (1 + legendre) */
    int64_t *S = calloc(r, sizeof(int64_t));
    uint64_t x = 1;
    for (long j = 0; j < q - 1; j++) { S[j % r] += lam((long)x, q); x = mulmod(x, g, q); }
    if (x != 1) return 4;
    printf("g %ld\naq %ld\ncard %ld\n", g, aq, card);
    for (long k = 0; k < r; k++) printf("%lld\n", (long long)S[k]);
    return 0;
  }

  if (argc == 3 && !strcmp(argv[1], "scan")) {
    /* primes q = 1 mod 7, q <= QMAX, q != 11: a_q from sum_a lambda(a/q) = (a_q-2)*lambda(0),
       and b_m = sum_k S_k C(k,m) mod 7 (m=0..6) for the order-7 quotient, basis g^k.
       Output per prime: q, v_7(q-1), a_q, v_7 #E(F_q), b_0..b_6. */
    long qmax = atol(argv[2]);
    for (long q = 29; q <= qmax; q += 14) {
      int isp = 1; for (long d = 3; d * d <= q; d += 2) if (q % d == 0) { isp = 0; break; }
      if (!isp) continue;
      long fac[64]; int nf = 0; long n = q - 1;
      for (long p = 2; p * p <= n; p++) if (n % p == 0) { fac[nf++] = p; while (n % p == 0) n /= p; }
      if (n > 1) fac[nf++] = n;
      long g = 2;
      for (;; g++) { int ok = 1; for (int i = 0; i < nf; i++) if (powmod(g, (q - 1) / fac[i], q) == 1) { ok = 0; break; } if (ok) break; }
      long S[7] = {0}; uint64_t x = 1;
      for (long j = 0; j < q - 1; j++) { S[j % 7] += lam((long)x, q); x = mulmod(x, g, q); }
      long tot = 0; for (int k = 0; k < 7; k++) tot += S[k];
      long aq = tot / phi[N] + 2;     /* lambda(0) = phi[(1:0)] = 2 */
      long card = q + 1 - aq;
      static const long C7[7][7] = {{1,0,0,0,0,0,0},{1,1,0,0,0,0,0},{1,2,1,0,0,0,0},{1,3,3,1,0,0,0},
                                    {1,4,6,4,1,0,0},{1,5,10,10,5,1,0},{1,6,15,20,15,6,1}};
      long b[7] = {0};
      for (int k = 0; k < 7; k++) for (int t = 0; t < 7; t++) b[t] += S[k] * C7[k][t];
      int v = 0; long t = q - 1; while (t % 7 == 0) { t /= 7; v++; }
      int ve = 0; t = card; while (t % 7 == 0) { t /= 7; ve++; }
      printf("%ld %d %ld %d", q, v, aq, ve);
      for (int t = 0; t < 7; t++) printf(" %ld", ((b[t] % 7) + 7) % 7);
      printf("\n");
    }
    return 0;
  }
  fprintf(stderr, "usage\n"); return 1;
}
