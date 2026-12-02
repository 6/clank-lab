# Gaussian networks with product formulas: Conjectures 6.1 and 6.3 proved, 6.2 disproved

[![Checks](https://github.com/6/clank-lab/actions/workflows/toric-gaussian-dags.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/toric-gaussian-dags.yml)

In a [network of normally distributed variables](https://en.wikipedia.org/wiki/Bayesian_network), each arrow says which earlier variable helps predict a later one. In 2021 Misra and Sullivant asked when all the equations among the covariances can be described using products. We prove that this happens exactly when each pair without a direct arrow is independent either on its own or after conditioning on one other variable, throughout the model. In that case the shortest connecting paths without colliding arrows determine all the equations. We also give infinitely many counterexamples to their construction when graphs glued at sinks meet exactly at those sinks and each added sink receives an arrow from every old vertex.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24759726](https://doi.org/10.5281/zenodo.24759726)

## Abstract

Each covariance in a Gaussian directed acyclic graph is a sum of monomials, one for each simple path between its vertices with no colliding arrowheads. Such a path is called a trek. Pratik Misra and Seth Sullivant proved that the covariance ideal is toric if each pair has at most one trek. We prove their Conjecture 6.1: toricity holds exactly when every pair joined by a trek has a unique shortest one and keeping its term preserves all polynomial identities. We prove their Conjecture 6.3 and its converse: toricity holds exactly when each nonadjacent pair can be d-separated by at most one vertex. Their Conjecture 6.2 proposes building every toric graph from complete graphs by safe gluing, gluing at sinks, or adding a sink. With overlap exactly at common sinks as in their Theorem 4.3 and the added sink receiving every possible arrow as in their Theorem 4.6, we give infinitely many counterexamples, including a graph on 25 vertices and a family with arbitrarily large square grid minors. Written proofs cover all graph sizes. Independent computations check the classification through five vertices.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

The proofs for all graphs are written and have not been checked in Lean. With Python 3 and Singular, the following command checks all graphs through five vertices and the three explicit counterexamples in about six minutes. [Individual commands and output hashes](checks/README.md)

```sh
sh checks/verify.sh
```

<img src="data/separator.svg" width="290" alt="Arrows from 1 to 3 and 4, from 2 to 3 and from 3 to 4.">

In this graph, conditioning on 3 blocks the chain from 2 to 4 and opens a path through 1. Conditioning on both 1 and 3 is necessary. The graph therefore fails the toricity criterion.

## Credits

Pratik Misra and Seth Sullivant posed the three conjectures, introduced the shortest-trek map and proved that one trek per supported pair suffices for toricity. Their subdivision example makes every new midpoint a source. Changing the arrows at selected midpoints preserves their sufficient condition and gives the counterexamples here. [Conjectures 6.1–6.3, Proposition 2.8 and Example 2.9](https://arxiv.org/abs/2105.13357v2)

Seth Sullivant's simple-trek formula supplies the covariance parametrization. The proof uses Gaussian conditional independence and completeness of graph separation, as developed by Spirtes, Glymour and Scheines and stated in Sullivant, Talaska and Draisma's work on trek separation. Garrote-López, Kushnerchuk and Solus study toricity after linear changes of coordinates using posets of polynomials, including trek polynomials for directed trees. [Trek separation](https://doi.org/10.1214/09-AOS760) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamToricGaussianDags2026,
  author       = {Graham, Peter},
  title        = {{Gaussian networks with product formulas: Conjectures 6.1 and 6.3 proved, 6.2 disproved}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/toric-gaussian-dags-v1/results/toric-gaussian-dags}},
  doi          = {10.5281/zenodo.24759726}
}
```
