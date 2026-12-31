# Graham's triangle conjecture is false for congruent copies: monochromatic right triangles in every 3-colouring of the plane

[![Checks](https://github.com/6/clank-lab/actions/workflows/long-right-triangles.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/long-right-triangles.yml)

Paint every point of a sheet of paper that stretches forever in all directions, using three colors. Can you keep the three corners of a particular triangle from ever landing on the same color? You get to see the triangle before you choose the coloring. In 1991 Ronald Graham [conjectured](https://doi.org/10.1007/978-1-0716-3597-1_45) that you can do it for any triangle. We prove that a sufficiently long, thin [right triangle](https://en.wikipedia.org/wiki/Right_triangle) defeats every coloring if you can also flip the triangle over. The proof gives no particular length to try.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25836700](https://doi.org/10.5281/zenodo.25836700)

Theorem 1 concerns congruent copies, including reflections. With only rotations and translations, Lemma 2 covers Lebesgue-measurable colorings. To our knowledge, the question remains open for arbitrary colorings under this restriction. The [Lean proof](lean/finite/Full.lean) of Theorem 1 is `Graham.Full.monochromatic`. The [formal statements](lean/README.md) say what each Lean file proves.

## Abstract

In 1991 Ronald Graham conjectured that for every triangle some three-coloring of the plane contains no monochromatic congruent copy of it. We disprove this: for every sufficiently large real $H$, every three-coloring of the plane contains a monochromatic congruent copy, possibly reflected, of the right triangle with legs $1$ and $H$. If only rotations and translations are allowed, we prove for such $H$ that every Lebesgue-measurable three-coloring has a positive measure of monochromatic copies; to our knowledge, the question for arbitrary colorings remains open. Using work of OpenAI, Plasma AI and Cr-Chromium-24, we turn a coloring with no monochromatic copy into a random coloring of a countable dense set of points in which the colors at any two distinct points are independent given the local color probabilities. Comparing the four right triangles in a $1 \times H$ rectangle, we then choose one color per point from these probabilities so that no triangle becomes monochromatic, and obtain a Borel coloring of the plane whose monochromatic copies form a set of measure zero, contradicting the measurable case. Lean checks the main theorem, including the required case of the rearrangement inequality of Christ and Iliopoulou.

This work has not yet been reviewed by experts. The proofs, Lean formalization, checks and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Lean proves Theorem 1 in full, including the parts of Lemmas 3 and 5 that it uses. Lean's kernel checks the proof during the build, and nanoda, a separate kernel, replayed it. An independent AI reader compared the main result's wording with its Lean statement. Some supporting lemmas' wording was not separately compared. A Lean proof can take a different route from the printed one.

Two more general statements have written proofs only. Lemma 3 starts from a coloring of the countable field and gives null sets for both orientations. Lemma 5 treats every countable real closed subfield of the reals. The paper outlines the finite spanning, interval, parity and rounding arguments in Appendices C.6, C.7, D.2 and E.1. Lean supplies the details of these steps.

The paper outlines the proof of Lemma 4 and the construction behind Lemma 2. Lean has the full proofs.

Three remarks in Section 1 of the paper are also proved only by hand. They say that every congruent copy of the triangle has the form in Theorem 1, that Lemma 2 holds for the mirror image too, and that a finite set of points in the countable field already forces a monochromatic copy.

Install [elan](https://github.com/leanprover/elan) and run these commands from this folder.

```sh
cd lean/finite
lake exe cache get
lake build graham/Graham Finite
cd ../check
lake build
```

Allow about 10–20 minutes on a four-core machine, plus download time. The first build checks the proof and the separate parity lemma in [Parity.lean](lean/Parity.lean). The second checks [Lemma 4](lean/check/Challenge.lean) with its rearrangement bound supplied. The [Lean guide](lean/README.md) explains how to replay the proof in a second kernel.

## Credits

Ronald Graham posed the [coloring question](https://fanchung.ucsd.edu/ron/papers/07_04_favorite_problems.pdf), and we follow Alexander Soifer's formulation by congruence. For arbitrary colorings we build on OpenAI's work on the chromatic number of the plane and its rigidity theorem for algebraic points. [Plasma AI](https://github.com/plasma-ai/erdos-173) extended that theorem to the algebraic closure of $\mathbb{Q}(x)$ for every real $x$ in October 2026, in a proof about two-colorings, and this covers the field we need. We prove the added algebraic step differently, for every subfield of the complex numbers containing i. We also build on Cr-Chromium-24's work on independence of pairs, parity on triples and extension to real points. Our additions are the parity argument excluding three probabilities of one half and the rounding rule on rectangles.

For the measurable argument, Lean proves the required case of a [rearrangement theorem](https://doi.org/10.1353/ajm.2022.0032) of Michael Christ and Marina Iliopoulou. Christ and Iliopoulou deduce their inequality for sets from one of [Tao](https://arxiv.org/abs/1711.04337), an analogue of [Pollard's bound](https://doi.org/10.1112/jlms/s2-8.3.460) for cyclic groups of prime order. We follow the same route in Lean, working directly with functions, and adapt Tao's proof, which uses an argument of [Ruzsa](https://doi.org/10.4064/fm-140-3-247-254).

Oswin Aichholzer and Daniel Perz colored the plane to avoid many triangles near the equilateral one, and [Mundinger and coauthors](https://proceedings.mlr.press/v267/mundinger25a.html) reported numerical evidence against the conjecture for triangles with one short side. Henry Bass treated two-color triangles with algebraic side ratios and showed the limits of pair statistics. The spectral and compact factor modules in [Finite/Transfer](lean/finite/Finite/Transfer/) adapt OpenAI's `openai/math` code under the [Apache License 2.0](lean/finite/Finite/Transfer/THIRD_PARTY_LICENSE-Apache-2.0.txt), and each adapted file records its source and changes.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamLongRightTriangles2026,
  author = {Graham, Peter},
  title = {{Graham's triangle conjecture is false for congruent copies: monochromatic right triangles in every 3-colouring of the plane}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/long-right-triangles-v2/results/long-right-triangles}},
  doi          = {10.5281/zenodo.25836700}
}
```
