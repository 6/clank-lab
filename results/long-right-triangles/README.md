# Some right triangle is monochromatic in every 3-coloring of the plane: a proposed disproof of Graham's conjecture

[![Checks](https://github.com/6/clank-lab/actions/workflows/long-right-triangles.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/long-right-triangles.yml)

Paint every point of a sheet of paper that stretches forever in all directions, using three colors. Can you keep the three corners of a particular triangle from ever landing on the same color? You get to see the triangle before you choose the coloring. In 1991 Ronald Graham [conjectured](https://www.cs.rit.edu/~spr/COURSES/CCOMP/soifer.pdf#page=636) that you can do it for any triangle. We propose that a sufficiently long, thin [right triangle](https://en.wikipedia.org/wiki/Right_triangle) defeats every coloring if you can also flip the triangle over. The proof gives no particular length to try.

Written proof, with Theorem 1 checked in Lean assuming a published inequality; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25784209](https://doi.org/10.5281/zenodo.25784209)

Theorem 1 allows reflections. For copies obtained by rotation and translation alone, Lemma 2 covers Lebesgue-measurable colorings, and the question for arbitrary colorings stays open. The [Lean proof](lean/Paper.lean) of Theorem 1 assumes one published inequality (Christ–Iliopoulou, Amer. J. Math. 144 (2022), Thm 1.5), stated in Lean as `Graham.ArcOverlap.ChristIliopoulouThm1_5` for second-countable groups and Borel functions only. The [formal statements](lean/README.md) say what each Lean file proves.

## Abstract

In 1991 Ronald Graham conjectured that for each triangle some three-coloring of the plane has no monochromatic congruent copy. We propose a disproof: for every sufficiently large real $H$, every three-coloring of the plane contains a monochromatic right triangle with legs $1$ and $H$. Our copies may be reflected, and for copies obtained by rotation and translation alone we prove this only for Lebesgue-measurable colorings. For arbitrary colorings, we show that a coloring with no monochromatic copy would yield a Borel coloring in which the monochromatic copies form a set of measure zero, contradicting the measurable case. This step builds on OpenAI's rigidity theorem for the algebraic points of the plane, which Plasma AI extended to transcendental lengths, and on Cr-Chromium-24's work on the colors of pairs of points; we pass from pairs to triangles by using all four right triangles in a $1 \times H$ rectangle. The Lean proof of the main theorem assumes a published rearrangement inequality of Christ and Iliopoulou.

This work has not yet been reviewed by experts. The proofs, Lean formalization, checks and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

2 steps were waived by the owner and are not machine-checked. Apart from those steps, every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; some supporting lemmas' wording was not separately compared.

The two steps are Lemma 3 as stated, for colorings of a countable field and with null sets for both orientations, and Lemma 5, for every countable real closed field. The paper gives written proofs of both. For four steps it gives only an outline and relies on Lean: finite spanning, forcing an interval, the parity argument and the rounding rule. Lean also proves the parts of the two lemmas that Theorem 1 uses. The Lean proofs of Theorem 1 and Lemmas 2 and 4 assume the inequality of Christ and Iliopoulou.

The paper also only outlines the proof of Lemma 4 and the construction behind Lemma 2. Lean has the full proofs.

Three remarks in Section 1 of the paper are also proved only by hand. They say that every congruent copy of the triangle has the form in Theorem 1, that Lemma 2 holds for the mirror image too, and that a finite set of points in the countable field already forces a monochromatic copy.

Install [elan](https://github.com/leanprover/elan) and run these commands from this folder.

```sh
cd lean
lake exe cache get
lake build
```

The initial build downloads dependencies and compiles the proofs. [Challenge.lean](lean/Challenge.lean) checks the axiom lists for the two inputs, Theorem 1, Lemma 2 and the conditional and local results. The cited inequality is an explicit hypothesis. There is no search or numerical certificate to replay.

## Credits

Ronald Graham posed the [coloring question](https://fanchung.ucsd.edu/ron/papers/07_04_favorite_problems.pdf), and we follow Alexander Soifer's formulation by congruence. For arbitrary colorings we build on OpenAI's work on the chromatic number of the plane and its rigidity theorem for algebraic points. [Plasma AI](https://github.com/plasma-ai/erdos-173) extended that theorem to the algebraic closure of $\mathbb{Q}(x)$ for every real $x$ in October 2026, in a proof about two-colorings, and this covers the field we need. We prove the added algebraic step differently, for every countable real closed field. We also build on Cr-Chromium-24's work on independence of pairs, parity on triples and extension to real points. Our additions are the parity argument excluding three probabilities of one half and the rounding rule on rectangles.

The measurable argument uses a [rearrangement theorem](https://doi.org/10.1353/ajm.2022.0032) of Michael Christ and Marina Iliopoulou. Oswin Aichholzer and Daniel Perz colored the plane to avoid many triangles near the equilateral one, and [Mundinger and coauthors](https://proceedings.mlr.press/v267/mundinger25a.html) reported numerical evidence against the conjecture for triangles with one short side. Henry Bass treated two-color triangles with algebraic side ratios and showed the limits of pair statistics. The spectral and compact factor modules in [Finite/Transfer](lean/Finite/Transfer/) adapt OpenAI's `openai/math` code under the [Apache License 2.0](lean/Finite/Transfer/THIRD_PARTY_LICENSE-Apache-2.0.txt), and each adapted file records its source and changes.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamLongRightTriangles2026,
  author = {Graham, Peter},
  title = {{Some right triangle is monochromatic in every 3-coloring of the plane: a proposed disproof of Graham's conjecture}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/long-right-triangles-v1/results/long-right-triangles}},
  doi          = {10.5281/zenodo.25784209}
}
```
