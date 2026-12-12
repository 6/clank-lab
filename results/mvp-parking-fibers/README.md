# The split-permutation conjecture for MVP parking is false from size 10 onward

[![Checks](https://github.com/6/clank-lab/actions/workflows/mvp-parking-fibers.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/mvp-parking-fibers.yml)

In MVP parking, an arriving car takes its preferred spot and sends the car already there to the first empty spot to the right. Selig and Zhu conjectured that the split pattern comes from the most preference lists at every size from six onward. A census confirms the maxima Harris and coauthors found through size eight and finds the unique winners at nine and ten. The split pattern wins at nine. A fixed swap beats it at every size from ten onward.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25135904](https://doi.org/10.5281/zenodo.25135904)

## Abstract

In MVP parking, an arriving car takes its preferred spot and bumps any occupant to the first vacant spot to its right. The fiber of an outcome is the set of successful preference lists that produce it. Conjecture 6.1 of Selig and Zhu says that the split permutation $(n-2,n-1,n-3,\ldots,0)$ has a largest fiber for every $n\ge6$. We show that it is a maximizer at sizes 6 through 9 and that the conjecture is false for every $n\ge10$. A recursion that removes the last car gives formulas in Motzkin numbers for the split fiber and for the fiber after a fixed swap. The swap gives a strictly larger fiber for every $n\ge10$. Exhaustive enumeration confirms the maxima Harris et al. reported through size 8, lists the five maximizers at size 6, and gives the maxima at sizes 9 and 10. At size 10, Selig and Zhu's split count of 2,383 is beaten by the swapped count of 2,391. The unique maximizer is $(8,9,7,5,6,4,3,2,1,0)$, with fiber size 2,400. Lean checks the inequality for all $n\ge10$ and the three size-10 counts. The global maximizers at sizes 11 and above remain open.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With Lean installed through elan, Python 3, and a C++17 compiler, run from this directory.

```sh
(cd lean && lake build)
python3 checks/check.py
```

The Lean proof establishes the strict comparison for every size from ten onward and the three individual counts at size ten. The census confirms the published maxima through size eight and checks the new maxima at nine and ten. Allow about a minute for the census and a few minutes for a fresh Lean build after dependencies are installed. [Formal statements and kernel replay](lean/README.md) · [Census](checks/README.md)

## Credits

Harris, Kamau, Martínez Mori and Tian introduced MVP parking, counted the decreasing fiber with Motzkin paths, and reported the maxima through size eight in Section 5, Table 1. They asked for the maximizers at sizes nine and above. Selig and Zhu compared the decreasing and split permutations and posed the split-permutation conjecture. [Outcome map and Motzkin paths](https://doi.org/10.54550/eca2023v3s2r11) · [Conjecture 6.1](https://arxiv.org/abs/2309.11788v2)

Adenbaum, Díaz Morera, Elder, Harris, Lynch and Martínez Mori gave the general removal recurrence for parking with bounded bumping cascades. The single-bump case of Theorem 2 gives the recurrence used here. Corollary 7 uses the direct-sum property, and the census adapts Pollak's circle argument as recounted by Stanley and Wang. [Parking Cascades](https://arxiv.org/abs/2608.00735) · [Pollak’s argument](https://math.mit.edu/~rstan/papers/pf.pdf)

[Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMvpParkingFibers2026,
  author       = {Graham, Peter},
  title        = {{The split-permutation conjecture for MVP parking is false from size 10 onward}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/mvp-parking-fibers-v1/results/mvp-parking-fibers}},
  doi          = {10.5281/zenodo.25135904}
}
```
