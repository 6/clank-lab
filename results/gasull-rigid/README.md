# The maximum number of limit cycles of cubic rigid systems

[![Checks](https://github.com/6/clank-lab/actions/workflows/gasull-rigid.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/gasull-rigid.yml)

A [limit cycle](https://en.wikipedia.org/wiki/Limit_cycle) is a closed path in the plane that is isolated among the closed paths of a system of differential equations. We study the systems $x'=-y+xF$, $y'=x+yF$, where $F$ is a real polynomial in $x$ and $y$ of degree at most two. They are called rigid because every solution other than the origin turns around the origin at the same constant angular speed. How many limit cycles can such a system have? Armengol Gasull asked in [2021](https://doi.org/10.1007/s40324-021-00244-3) whether the maximum is two. We prove that it is. Gasull, Rafel Prohens and Joan Torregrosa had found examples with two.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25576441](https://doi.org/10.5281/zenodo.25576441)

FULL: Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements.

Both parts of Theorem 1 and Proposition 2 are proved in Lean, with no cited theorem assumed. The paper gives an outline of that proof, not a full written proof. Lean does not check the paper's statements about earlier work.

## Abstract

We prove that a planar system $x'=-y+xF$, $y'=x+yF$, where $F$ is a real polynomial of degree at most two, has at most two limit cycles. Armengol Gasull asked whether two is the maximum, as the first of his open problems in low dimensional dynamical systems. Examples with two limit cycles were found by Gasull, Rafel Prohens and Joan Torregrosa, so the bound is sharp. The main step is an integral inequality for periodic orbits of multiplier one, in the case where uniqueness is not proved. Its proof compares the two halves of each turn, as José Luis Bravo Trinidad, Renhao Tian and Yulin Zhao did when $F$ has no constant term. The full theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 8 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper.

## Credits

Armengol Gasull posed the question. Gasull, Rafel Prohens and Joan Torregrosa found systems with two limit cycles and proved that there is at most one when $e^2\le4df$, where $dx^2+exy+fy^2$ is the quadratic part of $F$. Gasull and Héctor Giacomini gave another proof for $e^2<4df$. Gasull and Torregrosa proved that there is at most one when $F$ has no linear part. Luiz Fernando Gonçalves, Rodrigo Euzébio, Vitória Chaves Fernandes and Jaume Llibre proved this again, and also when $e^2>4df$ and both linear coefficients are nonzero and sufficiently small. José Luis Bravo Trinidad, Renhao Tian and Yulin Zhao proved that there is at most one when $F$ has no constant term, in a [preprint](https://arxiv.org/abs/2610.19340) of October 2026.

Our proof compares the two halves of a turn, as Bravo Trinidad, Tian and Zhao do, and pairs points in a similar way. It also uses that the systems form a rotated family in the constant term of $F$, as Gasull, Prohens and Torregrosa do. The proof is written in Lean with Mathlib. [Further credits](checks/README.md) list related work.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamGasullRigid2026,
  author = {Graham, Peter},
  title = {{The maximum number of limit cycles of cubic rigid systems}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/gasull-rigid-v1/results/gasull-rigid}},
  doi          = {10.5281/zenodo.25576441}
}
```
