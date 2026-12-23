# Twenty-vertex configurations on pentagons and domino tilings

[![Checks](https://github.com/6/clank-lab/actions/workflows/twenty-vertex-pentagons.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/twenty-vertex-pentagons.yml)

The twenty-vertex model is a model of [ice](https://en.wikipedia.org/wiki/Ice-type_model) on the [triangular lattice](https://en.wikipedia.org/wiki/Triangular_lattice): each edge gets a direction so that three edges enter and three leave every vertex. A [domino tiling](https://en.wikipedia.org/wiki/Domino_tiling) covers a region with 2 by 1 rectangles. In 2020 Philippe Di Francesco and Emmanuel Guitter conjectured that two such counts always agree: the configurations of the twenty-vertex model on a pentagon $P_{n,k}$ with fixed boundary, and the domino tilings of a triangle-like region $T_{n,k}$. For example, both counts are 29, 56 and 60 for $n=3$ and $k=0,1,2$. We prove the conjecture for all $n$ and $k$. Di Francesco had proved it for the three largest domains, $k=n-1$, $n-2$ and $n-3$. The proof rests on an identity for alternating sums that holds for an arbitrary linear functional, of which the two counts are one case.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25582940](https://doi.org/10.5281/zenodo.25582940)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording was not separately compared.

Seven steps have a different proof in Lean from the one printed in the paper. The three main ones are the column formula (Lemma 4), the independence step in Appendix A and the last step of Theorem 3. The printed versions of these seven steps are therefore not machine-checked. Section 5 of the paper lists all seven, and the [Lean notes](lean/README.md) describe the three main ones.

The step from domino tilings to families of nonintersecting Schröder paths is not covered by Lean. It is cited from Section 6.3.2 of Di Francesco and Guitter's paper, which defines the region $T_{n,k}$ by those paths (Proposition 1 of our paper).

## Abstract

We prove that the twenty-vertex model with extended domain wall boundary conditions of the third type on the pentagon $P_{n,k}$ has as many configurations as the extended triangle $T_{n,k}$ has domino tilings, for all $n$ and $k$. This was conjectured by Di Francesco and Guitter, and Di Francesco proved it for the three largest domains, $k=n-1$, $n-2$ and $n-3$. The number of configurations is therefore an explicit determinant of size $n$ at every truncation of the domain. The proof writes both counts as values of one coefficient functional and compares them through an identity for alternating sums that holds for an arbitrary linear functional on a quadratic algebra. The equality of the two counts is checked in Lean, with the tilings described by nonintersecting Schröder paths.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build can take a few minutes more. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) match them to the paper.

## Credits

Philippe Di Francesco and Emmanuel Guitter posed the question in [Twenty-vertex model with domain wall boundaries and domino tilings](https://doi.org/10.37236/8809) (Conjecture 11). That paper also gives the osculating path description of the configurations, the regions $T_{n,k}$ and the determinant for their tilings, all of which are used here. Di Francesco proved the cases $k=n-1$, $n-2$ and $n-3$ in [Twenty vertex model and domino tilings of the Aztec triangle](https://doi.org/10.37236/10227).

Sylvie Corteel, Frederick Huang and Christian Krattenthaler, in [Domino tilings of generalized Aztec triangles](https://arxiv.org/abs/2305.01774), generalized the tiling side and noted that the remaining cases were open. Di Francesco's product formula for the common number when $k=n-1$ was proved in [Determinant evaluations inspired by Di Francesco's determinant for twenty-vertex configurations](https://doi.org/10.1016/j.jsc.2024.102352) by Christoph Koutschan, Christian Krattenthaler and Michael Schlosser, in the paper of Corteel, Huang and Krattenthaler, and in [A short combinatorial proof of Di Francesco's conjecture on Aztec triangles](https://doi.org/10.1090/proc/17718) by Seok Hyun Byun and Mihai Ciucu. The tiling determinant is an instance of the Lindström–Gessel–Viennot lemma. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTwentyVertexPentagons2026,
  author = {Graham, Peter},
  title = {{Twenty-vertex configurations on pentagons and domino tilings}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/twenty-vertex-pentagons-v1/results/twenty-vertex-pentagons}},
  doi          = {10.5281/zenodo.25582940}
}
```
