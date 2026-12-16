# Marin's monodromy representation of the braid group of $G(3,3,3)$ is faithful

[![Checks](https://github.com/6/clank-lab/actions/workflows/marin-krammer-g333.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/marin-krammer-g333.yml)

A finite [complex reflection group](https://en.wikipedia.org/wiki/Complex_reflection_group) acts on complex space by symmetries that fix hyperplanes, and loops avoiding those hyperplanes form its [braid group](https://en.wikipedia.org/wiki/Braid_group). In 2007 Ivan Marin generalized the Lawrence–Krammer representation to a formal monodromy representation for every complex reflection group with a single conjugacy class of order-two reflections, and conjectured (Conjecture 6.3) that it is faithful for every nonrational complex parameter $m \in \mathbb{C} \setminus \mathbb{Q}$. We prove this conjecture for the non-real rank-three group $G(3,3,3)$ and every $m \in \mathbb{C} \setminus \mathbb{Q}$, building on the reflection relations of Ruth Corran and Matthieu Picantin, the dual Garside structure of David Bessis and Ruth Corran, and the complex braid group framework of Michel Broué, Gunter Malle, and Raphaël Rouquier. As a corollary, the complex braid group $B(3,3,3)$ is linear, settling the linearity part of Marin's Conjecture 7.2 for $G(3,3,3)$, and its pure braid group $P(3,3,3)$ is residually torsion-free nilpotent and biorderable.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25299522](https://doi.org/10.5281/zenodo.25299522)

## Abstract

Generalizing the Lawrence–Krammer representation that proved classical braid groups linear, Marin defined for each finite complex reflection group $W$ a formal monodromy representation $R_m$ of its braid group $B(W)$ depending on a complex parameter $m$ and a formal variable $h$, and conjectured that $R_m$ is faithful for every irrational $m$ when $W$ has a single conjugacy class of reflections. We prove this conjecture for $W = G(3,3,3)$: the nine-dimensional representation $R_m$ of $B(3,3,3)$ over $\mathbb{C}((h))$ is faithful for every $m \in \mathbb{C} \setminus \mathbb{Q}$. Consequently, $B(3,3,3)$ is linear and its pure braid group is residually torsion-free nilpotent and biorderable. Using the reflection relations of Corran and Picantin and the dual Garside structure of Bessis and Corran, we write $R_m$ as an explicit two-parameter matrix representation and show that no nontrivial normal form maps to the identity by degenerating one parameter and tracking signs of leading coefficients in the other. The proof of faithfulness is formally verified in Lean 4.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow several minutes for the first build, including downloading the Mathlib cache. The [challenge file](lean/Challenge.lean) restates the headline theorem and checks its axioms, and the [formalization notes](lean/README.md) describe the module layout.

## Credits

Ivan Marin introduced the generalized Krammer monodromy representation, proved faithfulness for ADE Coxeter groups and generic odd dihedral groups, posed Conjectures 6.3 and 7.2 in [arXiv:0711.3096](https://arxiv.org/abs/0711.3096) (*Journal of Algebra*, 2012), and established the pure-braid consequences of faithfulness (Theorem 7.1). Georges Neaime constructed explicit candidate Krammer representations of $B(3,3,3)$ and $B(4,4,3)$ from Birman–Murakami–Wenzl algebras and posed Conjecture 5.4.1 on their faithfulness in [arXiv:1812.03714](https://arxiv.org/abs/1812.03714).

Our proof adapts Daan Krammer's normal-form and positivity method using the reflection presentation of $B(3,3,3)$ due to Ruth Corran and Matthieu Picantin ([arXiv:0901.0645](https://arxiv.org/abs/0901.0645), *Journal of the London Mathematical Society*, 2011), the dual Garside structure of David Bessis and Ruth Corran ([arXiv:math/0403400](https://arxiv.org/abs/math/0403400), *Advances in Mathematics*, 2006), and the complex braid group framework of Michel Broué, Gunter Malle, and Raphaël Rouquier (1998). The entire proof of faithfulness is formalized from the definitions in Lean 4 using Mathlib; see [further credits](lean/README.md#further-credits) for the classical linearity precedents and verification tools.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMarinKrammerG3332026,
  author = {Graham, Peter},
  title = {{Marin's monodromy representation of the braid group of G(3,3,3) is faithful}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/marin-krammer-g333-v1/results/marin-krammer-g333}},
  doi          = {10.5281/zenodo.25299522}
}
```
