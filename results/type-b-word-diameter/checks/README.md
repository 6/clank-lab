# Reproducing the finite inequality

From the result directory, use Python 3.10 or later with assertions enabled.

```sh
python3 checks/check_galleries.py
```

The input is the three pairs `((0, 4), (1, 3), (3, 4))` in `CERTIFICATE`. The program generates every signed permutation in ranks two through four. For each, it groups root pairs that span the same plane using normalized exterior products. It keeps the planes using all coordinates for which every normal separates the two chambers. Exact rational crossing times distinguish the two orders in each plane. One positive denominator per endpoint clears its coordinates without changing any comparison.

| Rank | Patterns | With a counted flat | Flats | Sum for the three pairs | Tight with a counted flat |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 8 | 1 | 1 | 3 | 0 |
| 3 | 48 | 32 | 104 | 204 | 3 |
| 4 | 384 | 310 | 1152 | 1848 | 50 |

The checker tests the inequality for each pattern, then checks the totals in every column of the table. The four galleries numbered 1, 2, 3 and 4 in the paper have checker indices 0, 1, 3 and 4, respectively. In each index the three bits specify whether the start list is T, whether the end list is T and whether the end exponent is compared first. Paper pairs (1,4), (2,3) and (3,4) therefore correspond to checker pairs (0,4), (1,3) and (3,4). For a window w the endpoint belongs to the inverse chamber. This makes deleting positions agree with taking the signed pattern.

To test a failed certificate, run the following from the same result directory.

```sh
cd checks
python3 -B -c 'import check_galleries as c; c.CERTIFICATE=c.CERTIFICATE[:2]; c.check()'
```

It exits with an assertion for `((1, -3, -2), 4, 6)`. Deleting the third pair fails on 85 patterns. The original checker also tests the identity, the rank-two longest element, and Reiner and Roichman's sharp three-letter example. The argument taking the finite inequality to arbitrary rank is in Sections 2–4 of the paper.

## Further credits

Reiner and Roichman give the distance bound in Corollary 5.2 and the word-to-gallery correspondence in Remark 5.4. Their signed example just before Conjecture 5.9 has two reduced words. Gaetz and Gao's Theorem 1.1 treats ordinary permutations. Their Section 4.1 uses Simion's signed-pattern framework and gives the earlier signed estimate. [Reiner and Roichman, author version](https://arxiv.org/abs/0906.4768v4) · [Gaetz and Gao, author version](https://arxiv.org/abs/2105.08762v1) · [Simion, 2000](https://doi.org/10.37236/1487)
