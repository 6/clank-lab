# Verify the certificate

With Python 3.10 or later and standard Unix tools, run
`sh checks/verify.sh` from the result directory. There are no third-party
Python dependencies.

[dual.py](dual.py) checks the two local marking inequalities directly.
[erasure.py](erasure.py) compares the surviving signatures before and
after each possible erasure. Both enumerate the four-by-four arrays,
verify the integer inequality using the [strip potential](../data/potential.txt),
derive the [equality windows](../data/equality.txt), check their overlaps,
and test the compatible five-by-five arrays. The script compares all
admissibility verdicts, exact slacks, and five-square extensions, then
requires both programs to reject a changed potential for negative slack.
The agreement line is `all verdicts, slacks and extensions agree`.

| Fact in the paper | `dual.py` | `erasure.py` |
| --- | --- | --- |
| 56,122 admissible windows, nonnegative slack, and 176 tight windows | `covered(4)`, `check_dual` | `readouts(4)`, `redundant`, `scan` |
| Pruning to 96 and then 80 windows, five sensors per surviving window, and equality with the supplied list | `neighbours`, `main` | `trim`, `structure`, `main` |
| Type counts, transpose symmetry, and type agreement across overlaps | `families` | `structure` |
| AA common-parity form and parity across overlaps | `families` | `structure`, `bases` |
| AB east successor, band starts, complementary pairs, and realization of band windows | `families` | `structure`, `stripe` |
| 104 five-by-five arrays and all applicable redundancy tests | `five`, `covered(5)` | `extend`, `readouts(5)`, `redundant` |

`five` assembles every quadruple of windows matching across the four
edges and asserts agreement at every shared cell. `extend` enumerates
the nine bits outside each top-left window and keeps arrays whose other
three windows belong to the equality list.

The array encoding is row-major with the top-left bit least significant.
The potential has 4,096 entries in strip-index order. The equality list
is a sequence of four-digit hexadecimal window codes.

| File | SHA-256 |
| --- | --- |
| `data/potential.txt` | `18ee2afe94f29ebafb2850889a8c6794ee74d42610f8944f19846aea81ffccca` |
| `data/equality.txt` | `b6905a995b1969de16d98947542a780ba566f642656aab5cb6125bd46b13099a` |

## Further credits

Peter Slater introduced locating-dominating sets and later introduced the
study of single-fault tolerance. [Slater (1987)](https://doi.org/10.1002/net.3230170105),
[Slater (2002)](https://doi.org/10.1016/S0012-365X(01)00244-8).

Devin Jean and Suk Seo introduced redundant locating-dominating sets and
proved the local characterization tested here (arXiv v1, Theorem 2).
Their king-grid paper gives the $5/16$ placement in Figure 2(b).
[Jean and Seo (2023)](https://doi.org/10.1016/j.dam.2023.01.023),
[Jean and Seo (2026)](https://doi.org/10.61091/um128-04).

Derrick Stolee developed automated discharging by linear programming
(arXiv v1, §4). Ville Salo and Ilkka Törmä implemented it for subshift
densities in Diddy (arXiv v1, §7.2). These checkers derive the equality
configurations from the zeros of the strip potential using integer
arithmetic. [Automated discharging](https://arxiv.org/abs/1409.5922v1),
[Diddy](https://arxiv.org/abs/2305.01375v1).
