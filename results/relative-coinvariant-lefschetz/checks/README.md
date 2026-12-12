# Checking the two multiplication ranks

Run either command from the result folder. Python 3.10 or later suffices. The second command requires Singular 4.4.1p5 (release code 44105) on the executable path. Ubuntu 26.04 packages it as `1:4.4.1-p5+ds-1build1`. After installation both checks take seconds on a single core.

```sh
python3 checks/check.py
python3 checks/check.py --singular
```

Each command first tests the strong Lefschetz example $A(2,4)$ in degrees 4 to 5 and 4 to 6, then recomputes the fields of [the certificate](certificate.json) from the presentation. For the target it must recover ranks 73 and 73 and the coefficient list

```text
74 74 78 78 82 80 83 80 82 78 78 74 74
```

In degree $j=24+k$, subtracting the dimension of the component in degree $j$ of $A/(a^k)$ from the target dimension gives the rank. The [Python checker](check.py) uses Newton's identities and rational elimination on all monomial multiples of the four power sums. The [Singular program](ranks.sing) constructs the elementary symmetric relations by a resultant and counts standard monomials in weighted Gröbner bases. Its driver checks the untruncated Hilbert series against the product formula. Both cokernel dimensions are one. The [paper](../paper/paper.pdf) gives a four-monomial proof of the two failures independently of these calculations. The [Lean certificate](../lean/Challenge.lean) checks an explicit nonzero functional and the interval coefficients.

## Further credits

The defining presentation, Hilbert formula and weak Lefschetz question come from Remark 3.13 and Conjecture 3.15(2) of the 2018 manuscript. The Hilbert-function definition, Conjecture 1.2(3), Theorem 1.4(2) and the control at $m=2$ are in the 2025 paper. [McDaniel, Chen, Iarrobino and Macias Marques](https://arxiv.org/abs/1807.05869v2) · [Abdallah and McDaniel](https://doi.org/10.5802/alco.414)

Appendix B of Tony Newton's preprint compares a degree-two determinant for $2\le m\le 10$ and $2\le n\le 5$, and tests Hilbert conditions for $1\le m,n\le 30$. Both ranges include $(7,4)$. Table 1 gives all-degree strong Lefschetz tests for eight other pairs. Theorem 1.2 of Mao, Shi and Zhu proves unimodality of the partition polynomial for even $m$ or $n$ at least eleven. [Newton](https://doi.org/10.5281/zenodo.24877648) · [Mao, Shi and Zhu](https://arxiv.org/abs/2609.23779v2)
