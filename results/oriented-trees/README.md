# Proof of Bulín's conjecture on polymorphisms of finite oriented trees

[![Checks](https://github.com/6/clank-lab/actions/workflows/oriented-trees.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/oriented-trees.yml)

Give each edge of a [tree](https://en.wikipedia.org/wiki/Tree_(graph_theory)) a direction. Can we label the vertices of another graph with vertices of this tree so that each arrow maps to an arrow? This is a [graph homomorphism](https://en.wikipedia.org/wiki/Graph_homomorphism) problem. According to Bodirsky and coauthors, Hell, Nešetřil and Zhu asked in 1996 if some tree makes this problem easy to solve but beyond the reach of [local consistency](https://en.wikipedia.org/wiki/Local_consistency) checks. Does one symmetry of a tree force a whole family of symmetries? This question came up at the 2011 Toronto workshop. Jakub Bulín proved this for special trees. We prove Bulín's conjecture for all finite oriented trees. On a core tree, the symmetry suffices for local checks. By the bounded-width theorem of Barto and Kozik and the hardness theorem for trees failing the condition on their core, the answer to the 1996 question is no if P differs from NP.

<img src="data/figure.svg" width="650" alt="Left, seven circles joined by arrows, labeled 1, 2, 3, 3, 4, 5 and 6. Right, a tree with vertices 1 to 6, with arrows from 1 and 2 to 3, from 3 to 4 and 5, and from 6 to 5.">

A small example of the labeling question. Each point of the diagram on the left carries the number of a tree vertex. Every arrow between two points matches an arrow between the same numbers in the tree.

Written proof, with the idempotent case checked in Lean under two algebraic hypotheses; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25738968](https://doi.org/10.5281/zenodo.25738968)

## Abstract

We prove Jakub Bulín's conjecture on oriented trees, posed as a question at the 2011 Toronto workshop on Algebra and CSPs. If a finite oriented tree has a Taylor polymorphism, its polymorphism algebra generates a congruence meet-semidistributive variety. This extends Bulín's theorem for the subclass called special trees. An affine quotient of a subalgebra would force two walks to leave a vertex along different branches and one to return before the other. Comparing the walks in every band of heights rules this out. Lean checks the theorem for idempotent polymorphisms under two algebraic hypotheses.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan) and use a fresh Python environment. From this folder run

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
cd lean
lake build
```

Allow about a minute after downloads. See the [finite tests](checks/README.md) and [Lean guide](lean/README.md). For every finite oriented tree, `Triad.Affine.p18` proves Theorem 1 for the algebra of idempotent polymorphisms. It assumes `FiniteDivisorTheorem` and `SpecialWNUTheorem`, derived from the cited literature in Section 5. The written argument works with any weak near-unanimity operation. Lean uses a special one. The passage between the idempotent and full polymorphism algebras via Maróti and McKenzie and the complexity corollary via cores are by hand.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

## Credits

The algebraic question is [Problem 18 in Maróti's September 24, 2011 Toronto list](https://www.math.u-szeged.hu/~mmaroti/pdf/open/2011%20Toronto.pdf) and [Problem 19 in Barto's September 30 update](https://www.karlin.mff.cuni.cz/~barto/Articles/fields-2011-problems.pdf). [Jakub Bulín](https://arxiv.org/abs/1407.1779) proved the special-tree case and stated the general conjecture. [Manuel Bodirsky, Jakub Bulín, Florian Starke and Michael Wernthaler](https://arxiv.org/abs/2205.07528) verified the bounded-width prediction through 20 vertices and traced the complexity question to Pavol Hell, Jaroslav Nešetřil and Xuding Zhu.

We use the characterization by Miklós Maróti and Ralph McKenzie, results on finite algebras by Ralph Freese and Matthew Valeriote and by Benoit Larose, Matthew Valeriote and László Zádori, and the bounded-width theorem of Libor Barto and Marcin Kozik. We used Lean for the general theorem on idempotent operations and the triad case and Python with NetworkX for the finite tests. See [further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamOrientedTrees2026,
  author = {Graham, Peter},
  title = {{Proof of Bulín's conjecture on polymorphisms of finite oriented trees}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/oriented-trees-v2/results/oriented-trees}},
  doi          = {10.5281/zenodo.25738968}
}
```
