# Minimum-density redundant locating-dominating sets on the king grid

[![Checks](https://github.com/6/clank-lab/actions/workflows/king-grid-redundant-location.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/king-grid-redundant-location.yml)

Place sensors on an endless chessboard. Each sensor can see its own square and the eight squares a king can reach in one move. The surviving sensors must identify an intruder's square even after one sensor fails. Two families describe every optimal placement that repeats in two independent directions. Both yield placements that repeat in only one direction, and both attain the exact minimum density of $5/16$.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25156151](https://doi.org/10.5281/zenodo.25156151)

[Illustration of the two families](data/optima.pdf).

## Abstract

The minimum density of a redundant locating-dominating set on the infinite king grid is $5/16$. Each sensor watches its own site and the eight king-adjacent sites. The surviving sensors locate an intruder's exact site even after any one sensor fails. This closes the interval from Jean and Seo's $3/11$ lower bound to their periodic construction of density $5/16$. Up to translation and interchange of axes, two families account for every doubly periodic optimum. One consists of bands with an independent binary choice per band. The other occupies every even-even site and places sensors on alternate rows of the scaled odd-odd sublattice, with an independent alternating phase on each such row. Each family contains uncountably many singly periodic optima. For an arbitrary redundant set, the density tends to $5/16$ exactly when the fraction of four-by-four windows outside the two families tends to zero. An integer strip potential certifies the lower bound, and two exhaustive checks verify the local patterns from which we derive the classification.

This work has not yet been reviewed by experts. The proof, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, with Python 3.10 or later and standard Unix tools, run

```sh
sh checks/verify.sh
```

The [checker notes](checks/README.md) describe the certificate and the
tests, including a deliberately changed potential that both checkers
must reject.

## Credits

Peter Slater introduced locating-dominating sets and later introduced the
study of single-fault tolerance. Devin Jean and Suk Seo introduced
redundant locating-dominating sets and
proved the characterization used here (arXiv v1, Theorem 2). Their
king-grid paper gave the bounds $3/11$ and $5/16$ (print Theorem 4.2 and
Table 1). Its Figure 2(b) gives the optimal placement in the band family.
[Slater (1987)](https://doi.org/10.1002/net.3230170105),
[Slater (2002)](https://doi.org/10.1016/S0012-365X(01)00244-8),
[Jean and Seo (2023)](https://doi.org/10.1016/j.dam.2023.01.023),
[Jean and Seo (2026)](https://doi.org/10.61091/um128-04).

Ville Salo and Ilkka Törmä recorded the interval under the name $\alpha_2$
and reported that their periodic search left it unchanged (pp. 332–333).
Derrick Stolee developed automated discharging by linear programming
(arXiv v1, §4), which Salo and Törmä implemented for subshift densities in
Diddy (arXiv v1, §7.2). [Finding codes](https://doi.org/10.3233/FI-242186),
[Automated discharging](https://arxiv.org/abs/1409.5922v1),
[Diddy](https://arxiv.org/abs/2305.01375v1).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamKingGridRedundantLocation2026,
  author       = {Graham, Peter},
  title        = {{Minimum-density redundant locating-dominating sets on the king grid}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/king-grid-redundant-location-v1/results/king-grid-redundant-location}},
  doi          = {10.5281/zenodo.25156151}
}
```
