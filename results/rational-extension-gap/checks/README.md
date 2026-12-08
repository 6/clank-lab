# Exact hull and incidence checks

Install the GMP cddlib command-line tools (Debian package `libcdd-tools`). From the result directory, run the following in a Python environment.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
```

The constructor reads the 66 rational entries of the CKMSW matrix, enumerates every support and full-rank tight basis, and compares all 943 facet inequalities with cddlib’s hull of the 26 points. It constructs the multipliers, the marked entries and the 833 interval widths. A second verifier recomputes the slacks and the seven finite hypotheses from the arrays and runs cddlib in the reverse direction. Both conversions use the same GMP engine. [Published matrix, p. 289](https://doi.org/10.1137/16M1078835) · [Komei Fukuda’s cddlib](https://github.com/cddlib/cddlib/releases/tag/0.94m)

The same command reconstructs the hull independently with the Parma Polyhedra Library through pplpy. Starting from the rational point coordinates, it compares the affine dimension, the entire vertex set and every facet inequality in coprime integer coefficients. The SHA-256 of the complete command’s standard output is `98bfc605239c9c7083de8e6cead0bb4d79cb1bfe5a2647a3299419f33aa40a3e`. The geometric identification of the final matrix as a full slack matrix is proved in the paper. [Bagnara, Hill and Zaffanella on PPL](https://doi.org/10.1016/j.scico.2007.08.001)

## Further credits

Cohen and Rothblum posed the nonnegative-matrix question. CKMSW supplied the stochastic matrix used here. Shitov’s independent integer example uses nineteen real factors. Shitov’s *Universality and ∃R-completeness for the intermediate simplex problem*, Theorem 2 and Corollary 7, prescribes an algebraic coordinate in an intermediate simplex. Shitov’s *The smallest solution to a problem of Cohen and Rothblum*, pp. 1–2, gives a five-by-five matrix and a unique irrational intermediate tetrahedron. Each of the inner and outer rational polytopes has extension complexity five over both fields. [CKMSW, preprint Theorem 2](https://arxiv.org/abs/1605.06848) · [Shitov’s matrix](https://arxiv.org/abs/1605.07173) · [Shitov’s collection](https://doi.org/10.13140/RG.2.2.23118.63048)

Liu’s Theorem 3 and Lemma 5 give the wedge formula over the reals. Liu credits the splitting lower bound to Shitov’s *Extension complexity can be strictly subadditive under Cartesian products*, Lemma 6. Yannakakis’s Theorem 3 relates full slack matrices to extensions. Dvořák and Kolmogorov’s Theorem 1.1 supplies the equality alternative used in Lean. Komei Fukuda developed cddlib. [Liu](https://arxiv.org/abs/2611.33631v2) · [Yannakakis](https://doi.org/10.1016/0022-0000(91)90024-Y) · [Dvořák and Kolmogorov](https://doi.org/10.46298/afm.14253) · [cddlib](https://github.com/cddlib/cddlib)
