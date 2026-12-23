# Finite idempotent monoids are endomorphism monoids of subcubic graphs

[![Checks](https://github.com/6/clank-lab/actions/workflows/idempotent-monoids.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/idempotent-monoids.yml)

An endomorphism of a [graph](https://en.wikipedia.org/wiki/Graph_(discrete_mathematics)) is a map from its vertices to its vertices that sends neighbors to neighbors. Doing one after another gives a third, so the endomorphisms form a [monoid](https://en.wikipedia.org/wiki/Monoid), a set with an associative product and an identity. Call a monoid idempotent if $x^2=x$ for every element $x$. Is there one fixed limit on the number of neighbors per vertex such that every finite idempotent monoid is the endomorphism monoid of a graph within that limit? László Babai and Aleš Pultr asked this in [1980](https://doi.org/10.1016/0095-8956(80)90073-8) for monoids in which the order of the product does not matter, and then asked what happens for all finite idempotent monoids. We prove that three neighbors per vertex are always enough (such graphs are called subcubic), and that two are never enough for a monoid with more than one element. Kolja Knauer and Gil Puig i Surroca had proved in [2025](https://doi.org/10.1002/jgt.23262) that three are enough when the order of the product does not matter.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25582995](https://doi.org/10.5281/zenodo.25582995)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording, and remarks in the text that rest only on them, were not separately compared.

One step has a different proof in Lean. To show that two neighbors per vertex are not enough, the paper uses that a connected piece of such a graph is a path or a cycle, and Lean shifts along a maximal trail instead. The printed proof of that step is therefore not machine-checked. Neither is the proof by hand for the 14-vertex graph used in the construction, which Lean settles by checking all cases. The list is in [lean/README.md](lean/README.md).

## Abstract

Every finite monoid in which every element is idempotent is the endomorphism monoid of a finite simple graph of maximum degree $3$. This answers the second part of a question of László Babai and Aleš Pultr, whether graphs of bounded degree suffice. Kolja Knauer and Gil Puig i Surroca had settled the commutative case. Degree $3$ cannot be lowered: a monoid of this kind with more than one element is never the endomorphism monoid of a finite simple graph of maximum degree at most $2$. The key step shows that when such a monoid acts on a set, every class of a minimal nontrivial congruence has at most two elements. The theorem is checked in Lean, with no cited result assumed.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow about a minute and 3 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper.

## Credits

László Babai and Aleš Pultr posed the question. Kolja Knauer and Gil Puig i Surroca settled the commutative case, treated rectangular bands with an identity adjoined, and recalled the general question as open. Our proof follows their plan: represent the monoid by a digraph with colored arcs, reduce the number of arcs at each vertex, and replace the arcs by copies of a rigid graph. Replacing arcs by rigid graphs goes back to Zdeněk Hedrlín and Aleš Pultr. For groups, Pavol Hell and Jaroslav Nešetřil had proved that degree 3 suffices.

Results related to our key lemma are due to Igor Kozhukhov for semilattices, and to Kozhukhov and A. R. Haliullina and to Mojtaba Sedaghatjoo and Mohammad Roueentan for rectangular bands. The proof is written in Lean with Mathlib. [Further credits](checks/README.md) say what each of these works contains.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamIdempotentMonoids2026,
  author = {Graham, Peter},
  title = {{Finite idempotent monoids are endomorphism monoids of subcubic graphs}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/idempotent-monoids-v1/results/idempotent-monoids}},
  doi          = {10.5281/zenodo.25582995}
}
```
