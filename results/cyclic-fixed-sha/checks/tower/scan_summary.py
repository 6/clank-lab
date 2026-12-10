"""Summarize `msym11 scan QMAX` output (q, v_7(q-1), a_q, v_7 #E(F_q), b_0..b_6 mod 7),
and compare the counts for v_7 #E(F_q) = 1 with the paper's appendix of numerical
examples (exit status 1 on a difference).  Usage: python3 -I scan_summary.py FILE"""
import sys
from collections import Counter
rows = [list(map(int, l.split())) for l in open(sys.argv[1])]
order = lambda b: next((m for m in range(7) if b[m]), 7)
print(f'primes q = 1 mod 7 scanned: {len(rows)}, max q = {max(r[0] for r in rows)}')
e0 = [r for r in rows if r[3] == 0]
print(f'7 does not divide #E(F_q): {len(e0)}; b_0 != 0 in {sum(1 for r in e0 if r[4])}')
for name, S in (('v_7 #E(F_q) = 1', [r for r in rows if r[3] == 1]), ('v_7 #E(F_q) >= 2', [r for r in rows if r[3] >= 2])):
    print(f'{name}: {len(S)} primes; b_0 != 0 in {sum(1 for r in S if r[4])}, b_1 != 0 in {sum(1 for r in S if r[5])}; '
          f'T-adic order mod 7 (7 = theta = 0 mod 7): {sorted(Counter(order(r[4:]) for r in S).items())}')
    if name.endswith('= 1'):
        q2 = [r for r in S if order(r[4:]) == 2]
        print(f'  order exactly 2, by v = v_7(q-1): '
              f'{sorted((v, sum(1 for r in q2 if r[1] == v), sum(1 for r in S if r[1] == v)) for v in sorted(set(r[1] for r in S)))}'
              ' as (v, qualifying, all)')
one = [r for r in rows if r[3] == 1]
got = sorted(Counter(order(r[4:]) for r in one).items())
ok = len(one) == 348 and got == [(2, 295), (4, 46), (6, 6), (7, 1)]
print('counts agree with the paper (348 primes; r = 2, 4, >= 6 for 295, 46, 7)' if ok else 'counts differ from the paper')
sys.exit(0 if ok else 1)
