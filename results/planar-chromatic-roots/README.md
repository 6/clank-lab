# Real chromatic roots of planar graphs are dense between 3 and 4

[![Checks](https://github.com/6/clank-lab/actions/workflows/planar-chromatic-roots.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/planar-chromatic-roots.yml)

Vyacheslav Krushkal posted a [proof](https://hexagonmath.org/abs/2612.06741v1) of this theorem on December 23, 2026, before us. This work is a second, independent proof, checked in Lean. Its [version 1](https://github.com/6/clank-lab/tree/planar-chromatic-roots-v1/results/planar-chromatic-roots) appeared on December 24, 2026.

The [chromatic polynomial](https://en.wikipedia.org/wiki/Chromatic_polynomial) of a finite graph without loops counts the ways to color its vertices with $x$ colors so that neighbors differ. Its formula also makes sense when $x$ is not a whole number, and the real numbers where it is zero are the graph's real chromatic roots. Carsten Thomassen showed in 1997 that the roots of [planar graphs](https://en.wikipedia.org/wiki/Planar_graph), the graphs that can be drawn in the plane without crossings, come arbitrarily close to every number between 32/27 and 3, and conjectured the same between 3 and 4. T. J. Perrett and Thomassen proved this in 2018 outside a short interval around $\tau+2\approx3.618$, where $\tau$ is the [golden ratio](https://en.wikipedia.org/wiki/Golden_ratio). Gordon Royle and Melissa Lee gave an argument for the part of that interval below $\tau+2$. Krushkal's paper and this one prove density on the whole interval. Both also show that at every $x$ between 3 and 4 other than $\tau+2$ some planar graph has a negative chromatic polynomial. Results of W. T. Tutte and of Perrett and Thomassen show that this never happens at $\tau+2$ itself. Together with Thomassen's theorem, the roots are dense from 32/27 to 4. Thomassen's conjecture also says that planar graphs have no real chromatic roots from 4 upward, as George Birkhoff and Daniel Lewis had conjectured, and this work does not treat that part.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25593193](https://doi.org/10.5281/zenodo.25593193)

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting lemma's wording was not separately compared. That statement is Proposition 8 in Appendix C; another AI reader compared it with its Lean statement afterwards and found no difference in substance.

Not covered: the three-term form of the extension count in Section 2.

## Abstract

We give a proof, checked in Lean, of Thomassen's conjecture that the real chromatic roots of planar graphs are dense in the interval $[3,4]$. Krushkal posted a proof of this conjecture on December 23, 2026, the day before version 1 of this paper appeared. Our proof was found independently. Perrett and Thomassen had proved density outside a short interval around $\tau+2$, where $\tau$ is the golden ratio, and the part of that interval below $\tau+2$ is due to Royle and Lee. We also show, as Krushkal does, that for every $x$ in $(3,4)$ other than $\tau+2$ some planar graph has a negative chromatic polynomial at $x$. Results of Tutte and of Perrett and Thomassen exclude such a graph at $\tau+2$ itself. Our construction is a different one. Near $\tau+2$ it uses nested copies of a planar ring between two $4$-cycles and compares the real and complex eigenvalues of a $3\times 3$ matrix. The density theorem and the negative values are checked in Lean.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The `cache` command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build takes a few minutes more and needs about 12 GB of memory. [Challenge.lean](lean/Challenge.lean) states the theorems, the corollaries and Proposition 8. Lemma 6 is in [Positivity.lean](lean/PCD/Positivity.lean) and Proposition 7 in [Density.lean](lean/PCD/Density.lean). The [Lean notes](lean/README.md) match all of them to the paper. Lean checks Theorems 1 and 2, Corollaries 3 and 5, Lemma 6 and Proposition 7. Corollary 4 assumes Thomassen's theorem for 32/27 to 2, and Proposition 8 assumes part of Mactabi's Proposition 2.2 and the formula from Lemma 2.1. Tutte's theorem is quoted as background and not checked.

In four places the argument printed in the paper is not the one Lean checks. The general three-term form in Section 2 is not formalized, and Lean computes the matrices it needs directly. Lemma 6, the last step below $\tau+2$ in Section 2 and the recurrence in Appendix A are proved in Lean by a different argument. Section 4 of the paper describes these differences.

## Credits

Vyacheslav Krushkal posted [Density of real chromatic roots of four-connected planar triangulations](https://hexagonmath.org/abs/2612.06741v1) on December 23, 2026, the day before version 1 of this work ([tag](https://github.com/6/clank-lab/tree/planar-chromatic-roots-v1/results/planar-chromatic-roots) and [doi:10.5281/zenodo.25593193](https://doi.org/10.5281/zenodo.25593193)). Version 1 did not cite it. Krushkal's Theorems 1 and 2 and Corollary 3 imply our Theorems 1 and 2 and Corollaries 3, 4 and 5, and give the conclusion of Proposition 8 without its assumption. They also give simple roots, on four-connected planar triangulations of treewidth four with any large number $n$ of vertices, within a constant over $n$ of each point of a compact part of $(3,4)$. We found our proof independently. It adds a different construction, from small rings of vertices between 4-cycles, and a Lean check of both theorems. Lean also checks the passage from negative values to roots for every $x>2$, not only below 4. That passage is due to Perrett and Thomassen.

Carsten Thomassen posed the question in [The zero-free intervals for chromatic polynomials of graphs](https://doi.org/10.1017/S0963548397003131). The plan of the proof is due to T. J. Perrett and Thomassen, [Density of chromatic roots in minor-closed graph families](https://doi.org/10.1017/S0963548318000184): find planar graphs with negative values, then turn these into roots. Below $\tau+2$ the result is due to Gordon Royle and Melissa Lee. [Perrett's thesis](https://backend.orbit.dtu.dk/ws/portalfiles/portal/130447039/phd438_Perrett_T.pdf) reports it as Royle's, and Royle's [slides](https://web.archive.org/web/2021/https://homepages.dcc.ufmg.br/~gabriel/AGT/wp-content/uploads/2021/02/30_Gordon_Royle.pdf) give the argument. The slides also ask how to prove the part above $\tau+2$ and list computed roots there.

The strip of triangles used near 4 comes from Royle's [Planar triangulations with real chromatic roots arbitrarily close to four](https://arxiv.org/abs/math/0511304). R. Mactabi's preprint [Planar disk filters and real chromatic roots at Beraha numbers](https://arxiv.org/abs/2610.23989) proves that the roots of planar triangulations accumulate at $\tau+2$. For every point between $\tau+2$ and 4, its Proposition 2.2 gives a triangulated disk whose three transfer eigenvalues satisfy strict sign conditions. The preprint uses this to show that such roots also accumulate at every Beraha number in that range. It does not state that they are dense there. Gluing two copies of such a disk and adding one edge gives a planar graph with a negative value, so our result above $\tau+2$ also follows from that proposition. Lean checks this step but not the proposition. Kim Morrison's AI-written [preprint](https://hexagonmath.org/abs/2612.06522v1) on numbers just below 5, with a Lean proof, shows that planar graphs have positive values from a point just below 5 upward. For graphs in general, Zhichao Qin and Meiqiao Zhang's preprint [A complete characterization of chromatic roots](https://arxiv.org/abs/2612.25865) says exactly which numbers are chromatic roots. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPlanarChromaticRoots2026,
  author = {Graham, Peter},
  title = {{Real chromatic roots of planar graphs are dense between 3 and 4}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/planar-chromatic-roots-v2/results/planar-chromatic-roots}},
  doi          = {10.5281/zenodo.25593193}
}
```
