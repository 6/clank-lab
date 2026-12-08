# Milnor fiber boundary torsion for complex line arrangements

[![Checks](https://github.com/6/clank-lab/actions/workflows/milnor-boundary-torsion.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/milnor-boundary-torsion.yml)

A collection of lines in the complex projective plane determines a three-dimensional space called the Milnor fiber boundary. A loop in this space can represent a nonzero homology class even though tracing it several times gives zero. How do the intersections of the lines control these finite-order classes? Sakumi Sugawara posed a three-part conjecture about them in 2025. We prove that their orders divide the number of lines. We determine their group when every crossing of more than two lines has multiplicity coprime to that number. These classes all vanish exactly when all the lines, or all but one, go through a single point. The proof starts from Némethi and Szilárd’s description of the boundary and Sugawara’s plumbing calculation. [Line arrangements](https://en.wikipedia.org/wiki/Arrangement_of_lines) · [First homology](https://en.wikipedia.org/wiki/Homology_(mathematics))

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24981229](https://doi.org/10.5281/zenodo.24981229)

## Abstract

Sugawara conjectured three properties of the torsion subgroup $T$ of the integral first homology of the Milnor fiber boundary of a central arrangement of $n$ planes in $\mathbb{C}^3$, that is, of $n$ lines in the complex projective plane. We prove all three. Every element of $T$ has order dividing $n$. If every point where three or more lines meet lies on a number of lines coprime to $n$, then $T$ is a direct sum of copies of $\mathbb{Z}/n$, their number being the Euler characteristic of the complement of the lines in the projective plane. The homology is torsion free exactly when all lines pass through one point, or all but one do (pencils and near-pencils). Sugawara proved the formula for generic arrangements and, for even $n$ under the hypothesis of the second statement, that $T$ has at least that many summands of even order. Starting from the plumbing graph of the boundary, constructed by Némethi and Szilárd and made explicit for arrangements by Sugawara, we present $T$ as a quotient of the $\mathbb{Z}/n$-valued circulations on the bipartite graph of lines and intersection points. Langer's incidence inequality and a separate count at a point on many lines give the vanishing criterion. The proof is written; Lean checks the abstract cokernel comparison, the local point relations, the continued-fraction identities and the arithmetic inequalities.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From the result directory, run the first command with Python 3.10 or later. It compares two integral presentations on explicit arrangements and matches all 29 rows of Sugawara’s eight-line table. The remaining commands use Elan. Allow several minutes for the first Mathlib cache download. [Exact checks](checks/README.md) · [Lean statements](lean/README.md)

```sh
python3 checks/replay.py
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

The proof is written. Lean checks the abstract cokernel comparison, the local point relations, the continued-fraction string identities and the arithmetic inequalities, each from hypotheses that the written proof supplies. The cited theorems and the remaining steps are written proofs only. These steps are the identification with the plumbing matrix, the global incidence computations, the splitting in part (1), the order bound, and the Euler characteristic and incidence counts. Section 4 of the paper lists them.

![Two arrangements of six lines. Four lines meet at the origin on the left and five on the right.](data/threshold.svg)

For six lines, Langer’s incidence bound applies when at most four pass through a point. The proof treats the five-line pencil inside the right-hand arrangement separately.

## Credits

András Némethi and Ágnes Szilárd gave the plumbing algorithm and asked for a way to compute the torsion. Alexandru Suciu described the boundary for pencils and near-pencils, gave the expected formula for generic arrangements, and asked whether all the torsion consists of cyclic summands of order equal to the number of lines, a question repeated in a 2017 survey. Sakumi Sugawara proved the generic formula and posed Conjecture 1.4. Under the hypothesis of part (1) with an even number of lines, the sequel proves a lower bound on the number of even-order summands, and its Table 1 lists the torsion for the 29 eight-line multiplicity patterns. A simple general formula for the torsion invariant factors remains open. [Némethi and Szilárd](https://arxiv.org/abs/0909.0354) · [Suciu’s Milnor fibrations paper](https://arxiv.org/abs/1301.4851) · [Suciu’s survey](https://arxiv.org/abs/1607.06340) · [Sugawara’s conjecture](https://arxiv.org/abs/2404.01555v2) · [Sugawara’s even-order result](https://arxiv.org/abs/2512.01371v2)

Baldur Sigurðsson and Juan Viu-Sos proved that the boundary determines the intersection poset. Adrian Langer proved the incidence bound we use for arrangements with no point on more than two thirds of the lines, and Nicolaas de Bruijn and Paul Erdős proved the lower bound on the number of intersection points. OpenAI’s GPT-6.2 Astra and Sol models and Anthropic’s Opus 5.5 models contributed under the author's direction. [Sigurðsson and Viu-Sos](https://arxiv.org/abs/2512.05891) · [Langer, Proposition 11.3.1](https://arxiv.org/abs/math/0012180) · [de Bruijn and Erdős](https://users.renyi.hu/~p_erdos/1948-01.pdf)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMilnorBoundaryTorsion2026,
  author       = {Graham, Peter},
  title        = {{Milnor fiber boundary torsion for complex line arrangements}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/milnor-boundary-torsion-v1/results/milnor-boundary-torsion}},
  doi          = {10.5281/zenodo.24981229}
}
```
