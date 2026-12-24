# A cubic system with three algebraic limit cycles

[![Checks](https://github.com/6/clank-lab/actions/workflows/three-algebraic-limit-cycles.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/three-algebraic-limit-cycles.yml)

A [limit cycle](https://en.wikipedia.org/wiki/Limit_cycle) of a planar polynomial differential system is a closed orbit with no other closed orbit nearby. It is algebraic if it lies on an irreducible algebraic curve that the system leaves invariant. Jaume Llibre, Rafael Ramírez and Natalia Sadovskaia conjectured in 2010 that a system of degree $n$ has at most $1+(n-1)(n-2)/2$ algebraic limit cycles and that this number is attained. For cubic systems that is two. The paper gives an explicit cubic system with three, all on one curve of degree five, so the conjecture fails for $n=3$. It says nothing about other degrees, and the maximum for cubic systems remains unknown.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25584959](https://doi.org/10.5281/zenodo.25584959)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording, and remarks in the text that rest only on them, were not separately compared.

## Abstract

We give an explicit planar polynomial differential system of degree three with three algebraic limit cycles. They lie on one irreducible invariant curve of degree five, and the divergence has a positive integral over a period of each. Llibre, Ramírez and Sadovskaia conjectured that the maximum number of algebraic limit cycles in degree $n$ is $1+(n-1)(n-2)/2$. This is two for cubic systems, so the conjecture fails in degree three. The example concerns degree three only, and the maximum for cubic systems remains unknown. The theorem and its corollary are checked in Lean.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build takes a few minutes more and about 8 GB of memory. [Challenge.lean](lean/Challenge.lean) states the results, and the [Lean notes](lean/README.md) match them to the paper.

The Lean proofs follow the printed ones, apart from two small differences listed in Section 3 of the paper. Lean does not check one known fact, used in a side remark: where exactly two branches of a curve cross transversally, the Hessian determinant is not zero (William Fulton, *Algebraic Curves*, Problem 3.4). The remark explains why Xiang Zhang's theorem does not apply to our curve. No result of the paper rests on it.

## Credits

The conjecture is due to Jaume Llibre, Rafael Ramírez and Natalia Sadovskaia, [On the 16th Hilbert problem for algebraic limit cycles](https://doi.org/10.1016/j.jde.2009.11.023), who also proved a bound when all invariant curves are generic: $1+(n-1)(n-2)/2$ for even $n$ and $(n-1)(n-2)/2$ for odd $n$. Xiang Zhang, [The 16th Hilbert problem on algebraic limit cycles](https://doi.org/10.1016/j.jde.2011.06.008), proved the same bounds for systems with "only nodal invariant algebraic curves taking into account the line at infinity" ([Theorem 1.1](https://arxiv.org/abs/1407.7946)). For cubic systems both theorems allow at most one algebraic limit cycle. Our curve is singular at $(1,0)$ and $(-1,0)$. Lean proves the Hessian determinant is zero there, so Zhang's theorem does not apply. Llibre and Zhang state the cubic case as an open problem in [their survey](https://doi.org/10.1016/j.exmath.2020.03.001), which also gives cubic systems with two algebraic limit cycles, and Llibre restated the conjecture in [Algebraic limit cycles](https://doi.org/10.1142/S0218127425400085).

Tomislav Plesa, Radek Erban, Armengol Gasull and Gheorghe Craciun quote two as the lower bound for cubic systems in [From algebraic curves to chemical limit cycles](https://arxiv.org/abs/2611.40065). Prince Anand announces a counterexample to a related conjecture of Zhang in [a 2026 preprint](https://doi.org/10.5281/zenodo.24521383): a foliation of degree three with two limit cycles, whose planar system may have degree four. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamThreeAlgebraicLimitCycles2026,
  author = {Graham, Peter},
  title = {{A cubic system with three algebraic limit cycles}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/three-algebraic-limit-cycles-v1/results/three-algebraic-limit-cycles}},
  doi          = {10.5281/zenodo.25584959}
}
```
