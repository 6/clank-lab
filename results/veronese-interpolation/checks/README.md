# Finite checks of the configuration

From the bundle root, with Python 3.10 or later and no other packages, run `sh checks/verify.sh`. It takes under a second and ends with the line

```text
12 configurations recomputed; both altered certificates rejected
```

The checks use the configuration of Section 3 of the paper with $t_j=j$ and $a_s=-s$. Polynomials are written by their ordinary coefficients, constant term first.

- [direct_tangent.py](direct_tangent.py) builds the points by multiplying linear factors, checks every incidence with the hyperplanes $f(t_j)=0$, checks the relation of Lemma 4 over the rationals on every monomial of degree $d+1$ with the paper's weights, and computes the rank of the Jacobian of the map $(A;v)\mapsto(A\nu(v_i))_i$ modulo 65521. For a valid configuration it records the pivot columns and the value of that maximal minor. Run `python3 direct_tangent.py N D MODE` for one case, with `MODE` one of `valid`, `duplicate` or `line`.
- [replay_minors.py](replay_minors.py) rebuilds the points from elementary symmetric functions, expands powers of linear forms and their directional derivatives, and recomputes each recorded minor by its own column reduction. It does not import the first program.
- [certificates.json](certificates.json) holds the twelve records: seven valid configurations, three with a repeated point and two with a point moved onto a line through $d+1$ of the points $p_I$.

The script `verify.sh` recomputes every record, replays the seven minors, and confirms that a minor changed by one and a repeated pivot column are both rejected. The entries are integers, so a nonzero minor modulo 65521 is nonzero over the rationals and the Jacobian has full row rank in characteristic zero.

| $n$ | $d$ | rows | columns | minor modulo 65521 |
|---:|---:|---:|---:|---:|
| 1 | 3 | 24 | 28 | 3437 |
| 2 | 1 | 18 | 27 | 8 |
| 2 | 2 | 54 | 63 | 45923 |
| 2 | 3 | 130 | 139 | 26576 |
| 2 | 4 | 270 | 279 | 46415 |
| 3 | 2 | 140 | 156 | 10351 |
| 3 | 3 | 480 | 496 | 25540 |

## Further credits

Landesman and Patel posed the question as Question 7.6 of their paper on del Pezzo surfaces, after Question 6 of its first arXiv version, and asked for the number of Veronese varieties as Question 7.7. Landesman's thesis, advised by Joe Harris and Patel, poses the same questions as Questions 9.1.1 and 9.1.2, and in Question 9.1.3 asks whether two such Veronese varieties meet in positive dimension. Theorem A.7 of the paper on del Pezzo surfaces gives the equivalent forms of interpolation used in Appendix A. [Landesman and Patel](https://doi.org/10.2422/2036-2145.201702_019) · [First version](https://arxiv.org/abs/1601.05840v1) · [Thesis](https://arxiv.org/abs/1605.01117v1)

Coble's Theorem 19 gives four quadratic Veronese surfaces through nine general points of five-dimensional space. Landesman and Patel's Theorem 5.6 reproves it and adds the count of two in characteristic two. Their Theorem 6.1 and Remark 6.20 treat cubic surfaces. Landesman's Theorem 1.1 proves interpolation for smooth varieties of minimal degree. Shang's Theorem 1.1 treats quadratic Veronese varieties of odd dimension. Deopurkar and Patel's Theorem 1.2 counts 4246 cubic Veronese surfaces through thirteen general points. Iwasaki's Proposition 3.19 reproves Coble's count through Goppa duality for surfaces. [Coble](https://doi.org/10.1090/S0002-9947-1922-1501210-8) · [Minimal degree](https://doi.org/10.1093/imrn/rnx010) · [Shang](https://arxiv.org/abs/2411.16672v1) · [Deopurkar and Patel](https://arxiv.org/abs/2411.14232v1) · [Iwasaki](https://arxiv.org/abs/2510.11951v1)

The points $p_I$ form a natural lattice in the sense of Chung and Yao, whose Lagrange fundamental polynomials are products of the hyperplanes missing a node. The hyperplanes $f(t)=0$ osculate the rational normal curve $t\mapsto(z-t)^n$, so both sets of points here are contact star configurations in the sense of Definition 1.1 of Carlini, Catalisano, Favacchio and Guardo, whose Theorem 4.3 concerns unions of two such configurations on a conic. Eisenbud and Popescu survey the Gale transform, the duality behind linear relations such as that of Lemma 4. Agostini, Ramesh and Shen study Veronese maps on Grassmannians. [Chung and Yao](https://doi.org/10.1137/0714050) · [Contact stars](https://arxiv.org/abs/2102.05128) · [Eisenbud and Popescu](https://eisenbud.github.io/papers/pdfs/2000-003.pdf) · [Agostini, Ramesh and Shen](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/2746)
