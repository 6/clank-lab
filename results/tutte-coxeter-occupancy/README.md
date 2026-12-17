# Maximizing the hard-core occupancy fraction of cubic graphs of girth at least seven up to activity one

[![Checks](https://github.com/6/clank-lab/actions/workflows/tutte-coxeter-occupancy.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/tutte-coxeter-occupancy.yml)

An [independent set](https://en.wikipedia.org/wiki/Independent_set_(graph_theory)) in a graph is a set of vertices with no two joined by an edge. Choose one at random, giving a set of size $k$ weight $\lambda^k$. What is the largest expected fraction of vertices chosen if each vertex has three neighbors and every cycle has length at least seven? Perarnau and Perkins proposed the [Tutte–Coxeter graph](https://en.wikipedia.org/wiki/Tutte%E2%80%93Coxeter_graph) in 2018. Cambie and Jooken disproved this for $\lambda > 17$ and proposed the range $0 < \lambda \le 1$. Building on Hughes's bound, we prove the proposed maximum throughout that range. Every such nonempty finite simple graph on $n$ vertices has at most $476187^{n/30}$ independent sets.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25322442](https://doi.org/10.5281/zenodo.25322442)

## Abstract

For every nonempty finite simple cubic graph G on n vertices of girth at least 7 and every activity λ in (0, 1], we prove that the hard-core occupancy fraction satisfies α_G(λ) ≤ α_{H_{3,8}}(λ), where H_{3,8} is the 30-vertex Tutte–Coxeter graph. Integrating gives Z_G(λ)^{1/n} ≤ Z_{H_{3,8}}(λ)^{1/30} and i(G)^{1/n} ≤ 476187^{1/30}, settling the (3, 8) case of Perarnau and Perkins's Conjecture 1 and the (0, 1] restriction of their Conjecture 3 proposed by Cambie and Jooken after refuting it for λ > 17. Building on Hughes's depth-three side-type transport, 5,195-view reduction, and Lean-verified approximate bound, we sum over exterior independent sets and repay the remaining deficit through an exterior erasure and contact-insertion argument paired with an exact three-piece polynomial dual. Verification consists of Lean-checked assembly plus Python-certified inequalities: Lean derives Theorem 1 from a graph-side interface (Geometry K) that is not built in Lean; Python certifies the finite view inequalities and catalog completeness; and the graph-side geometry, which enters Lean as a hypothesis, and the integration to Corollary 2 are proved by hand.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization, and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Python 3, a C compiler and [elan](https://github.com/leanprover/elan). Allow about three minutes plus the initial Lean download. From this folder run

```sh
cd checks
sh verify.sh --referee
sh lean.sh
```

The [verification guide](checks/README.md) describes the two independent checkers, the orbit counts, the Lean modules and the parts proved on paper. The [toolchain](lean/lean-toolchain) pins the Lean version used in the checks.

## Credits

Guillem Perarnau and Will Perkins [posed the conjectures](https://arxiv.org/abs/1611.01474) and proved the Heawood bound. Stijn Cambie and Jorik Jooken [found the counterexample at high activity](https://arxiv.org/abs/2311.05542) and proposed the range studied here. Tyler B. Hughes [used depth-three transport and 5,195 views](https://doi.org/10.5281/zenodo.25185471) to obtain a Lean-verified approximate bound. We use that framework and compare different exterior independent sets to close the gap.

The [occupancy method](https://arxiv.org/abs/1508.04675) is due to Ewan Davies, Matthew Jenssen, Will Perkins and Barnaby Roberts. Davies, Jenssen and Perkins [strengthened the Heawood bound](https://arxiv.org/abs/2004.06695) for large graphs. Jad Nasser [compared two degree-ten Moore graphs](https://doi.org/10.5281/zenodo.25050808). The present proof uses exact integer arithmetic in Python and partial formalization in Lean.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTutteCoxeterOccupancy2026,
  author = {Graham, Peter},
  title = {{Maximizing the hard-core occupancy fraction of cubic graphs of girth at least seven up to activity one}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/tutte-coxeter-occupancy-v1/results/tutte-coxeter-occupancy}},
  doi          = {10.5281/zenodo.25322442}
}
```
