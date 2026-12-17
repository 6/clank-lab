# Marin's monodromy representation of the braid group of $G(3,3,3)$ is faithful

[![Checks](https://github.com/6/clank-lab/actions/workflows/marin-krammer-g333.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/marin-krammer-g333.yml)

A finite [complex reflection group](https://en.wikipedia.org/wiki/Complex_reflection_group) acts on complex space by symmetries that fix hyperplanes, and loops avoiding those hyperplanes form its [braid group](https://en.wikipedia.org/wiki/Braid_group). In 2007 Ivan Marin generalized the Lawrence–Krammer representation to a formal monodromy representation for every complex reflection group with a single conjugacy class of order-two reflections, and conjectured (Conjecture 6.3) that it is faithful for every nonrational complex parameter $m \in \mathbb{C} \setminus \mathbb{Q}$. We prove this conjecture for the non-real rank-three group $G(3,3,3)$ and every $m \in \mathbb{C} \setminus \mathbb{Q}$, building on the reflection relations of Ruth Corran and Matthieu Picantin, the dual Garside structure of David Bessis and Ruth Corran, and the complex braid group framework of Michel Broué, Gunter Malle, and Raphaël Rouquier. As a corollary, the complex braid group $B(3,3,3)$ is linear, settling the linearity part of Marin's Conjecture 7.2 for $G(3,3,3)$, and its pure braid group $P(3,3,3)$ is residually torsion-free nilpotent and biorderable.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25324997](https://doi.org/10.5281/zenodo.25324997)

## Abstract

We prove Marin's Conjecture 6.3 for the complex reflection group $G(3,3,3)$: for complex parameter $m \in \mathbb{C} \setminus \mathbb{Q}$, the nine-dimensional monodromy representation $R_m$ of its braid group $B(3,3,3)$ over formal Laurent series $\mathbb{C}((h))$ is faithful. Hence $B(3,3,3)$ is linear; linearity of $B(e,e,n)$ for other $e, n \ge 3$ remains open. From Corran and Picantin's four-generator presentation, we build a $9 \times 9$ matrix model over a two-parameter Laurent ring. Adapting Krammer's method to normal forms from Bessis and Corran, we set one parameter to zero and use a positivity invariant on the other to rule out kernel elements. Faithfulness is checked in Lean 4.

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
  howpublished = {\url{https://github.com/6/clank-lab/tree/marin-krammer-g333-v3/results/marin-krammer-g333}},
  doi          = {10.5281/zenodo.25324997}
}
```
