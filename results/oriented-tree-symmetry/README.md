# A commutative idempotent binary polymorphism suffices for totally symmetric polymorphisms on finite oriented trees

[![Checks](https://github.com/6/clank-lab/actions/workflows/oriented-tree-symmetry.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/oriented-tree-symmetry.yml)

Give each edge of a finite [tree](https://en.wikipedia.org/wiki/Tree_(graph_theory)) a direction. Suppose a rule combines any two vertices with the same result in either order, returns a vertex unchanged when paired with itself, and respects arrows. That last condition means that combining the tails of two arrows gives a vertex with an arrow to the combination of their heads. The [2011 Toronto workshop](https://www.math.u-szeged.hu/~mmaroti/pdf/open/2011%20Toronto.pdf#page=5) asked whether such a rule guarantees one for any positive number of inputs, ignoring order and repetitions. We show that it does, using a way of rooting trees adapted from [Jakub Bulín](https://arxiv.org/abs/1407.1779).

![A tree with 25 vertices in five levels. Arrows point up. Each of the three branches forks again at level two.](checks/tree.svg)

One of the checked examples. Removing level zero separates the three colored branches. Staying between levels one and four lets a walk change leaves within a branch, but it cannot cross to another color.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25741154](https://doi.org/10.5281/zenodo.25741154)

## Abstract

Every finite oriented tree with a commutative idempotent binary polymorphism has totally symmetric idempotent polymorphisms of every positive arity. This settles the finite case of a question from the Toronto workshop on algebra and constraint satisfaction. One map on nonempty vertex sets induces these operations in every positive arity. We construct it by adapting Bulín's rooting argument to control walks in a tree of vertex classes. Lean verifies the main theorem.

This work has not yet been reviewed by experts. The proof, Lean formalization, computations, code, independent checks and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main result's wording with its Lean statement.

Lean checks Theorem 1 in [Toronto.main](lean/Toronto.lean). The [definitions](lean/Toronto/Lists.lean) use the set of entries of a tuple, and the same function on sets works in every positive arity. The Lean proof treats one pair of endpoints at a time and uses one proper nonempty closed invariant subset. The paper proves simultaneous replacement in Steps 4.1 and 5.1 and a partition into closed blocks in Step 6.1.

Install Git and [elan](https://github.com/leanprover/elan). From this directory, allow several minutes for the first build with Lean 4.34.0 and the pinned Mathlib.

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Data.Fintype.Powerset Mathlib.Data.Finset.Max
lake build
cd ..
```

The [independent exact checks](checks/README.md) test the walk constructions on examples. In a Python 3.14 virtual environment, these take a few seconds after installation.

```sh
python3 -m pip install -r checks/requirements.txt
sh checks/run.sh
```

## Credits

The workshop list reports positive answers for special triads and polyads in work by Libor Barto, Jakub Bulín, Marcin Kozik, Miklós Maróti and Todd Niven. For special polyads, [Barto and Bulín](https://www.karlin.mff.cuni.cz/~barto/Articles/polyads.pdf#page=15) give the argument at the end of the proof of Theorem 3.2(ii). The question is Problem 19 in Maróti's copy and Problem 20 in [Barto's copy](https://www.karlin.mff.cuni.cz/~barto/Articles/fields-2011-problems.pdf#page=5). Bulín's Lemma 5.6 suggests the choice of a root for the tree of boundary classes.

[Manuel Bodirsky, Jakub Bulín, Florian Starke and Michael Wernthaler](https://doi.org/10.1007/s10601-023-09341-8) studied trees through 19 vertices. Their exceptional 19-vertex tree C lacks a commutative idempotent binary polymorphism. The example checks here use Python and NetworkX.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamOrientedTreeSymmetry2026,
  author = {Graham, Peter},
  title = {{A commutative idempotent binary polymorphism suffices for totally symmetric polymorphisms on finite oriented trees}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/oriented-tree-symmetry-v1/results/oriented-tree-symmetry}},
  doi          = {10.5281/zenodo.25741154}
}
```
