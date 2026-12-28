# Fast Staller wins in the Maker–Breaker domination game on trees, answering the tree case of a question of Bujtás, Dokyeesun and Klavžar

[![Checks](https://github.com/6/clank-lab/actions/workflows/staller-speed-trees.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/staller-speed-trees.yml)

In the [Maker-Breaker](https://en.wikipedia.org/wiki/Maker-Breaker_game) domination game two players, Dominator and Staller, take turns claiming vertices of a [graph](https://en.wikipedia.org/wiki/Graph_(discrete_mathematics)). Staller wins by claiming some vertex together with all its neighbors. In 2023 Csilla Bujtás, Pakanun Dokyeesun and Sandi Klavžar asked how hard it is to decide whether Staller, moving first, can win within a given number of moves, and asked it in particular for [trees](https://en.wikipedia.org/wiki/Tree_(graph_theory)). We give an algorithm for trees with $n$ vertices that uses at most $70n^4$ counted operations on integers of at most $2^{n-1}n$. An operation is an addition, a subtraction, a comparison or a step on a bounded number of list entries and tree nodes. The tree is given in rooted form, and the cost of reading the input and of capping the number of moves at $n$ is not counted. On general graphs already deciding who wins is PSPACE-complete, as Eric Duchêne, Valentin Gledel, Aline Parreau and Gabriel Renault proved. Bujtás and Dokyeesun found the number of moves for paths, and with Klavžar they found it for every star with subdivided legs, except when there are at least four legs and each has an even number of vertices, not counting the center. We determine it in that case. The work builds on their description of the winning structures in a tree and on the theory of edge rankings.

For the tree obtained by subdividing every edge of a tree once, the number of moves is one more than the edge ranking number of the original tree.

Written proof, with the game theorems and algorithms checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25718511](https://doi.org/10.5281/zenodo.25718511)

## Abstract

In the Maker-Breaker domination game two players alternately claim vertices of a graph, and one of them, Staller, plays as Maker: she wins if she claims some vertex and all its neighbors. We give an algorithm that decides, for a tree on $n$ vertices in rooted form and a positive integer $k$, whether Staller, moving first, can win within $k$ of her moves, with at most $70n^4$ elementary operations on integers at most $2^{n-1}n$, not counting reading the input or capping $k$ at $n$. It extends a rule of Giliberti, Hajiaghayi and Yun for edge rankings, certain edge labelings of a given tree, to trees chosen inside the input tree, and, with each operation counted as one, it answers the tree case of a question of Bujtás, Dokyeesun and Klavžar. We also determine the number of moves she needs on subdivided stars whose legs, not counting the center, all have an even number of vertices, including the case of four or more legs that they left open. The paper derives both results from an exact description of how fast Maker can claim a whole hyperedge of a finite hypergraph with nonempty hyperedges whose vertex-hyperedge incidence graph has no cycle. The results are checked in Lean, with those for the tree algorithm and the stars proved there from the published characterization of Bujtás, Dokyeesun and Klavžar.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake build
```

The first run downloads Lean. The build itself takes less than a minute. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) match them to the paper and list what is not proved in Lean.

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording was not separately compared.

Five of the Lean proofs, those of Theorem 1 (i) and (iii), Theorem 2, equation (1) and Corollary 8, assume Theorem 3.5 of Csilla Bujtás, Pakanun Dokyeesun and Sandi Klavžar, [Maker-Breaker domination game on trees when Staller wins](https://doi.org/10.46298/dmtcs.10515). The paper proves these results without assuming it, except for the constants in Theorem 1 (iii). Lean does not check that derivation. The constants are proved only in Lean, and don't depend on Theorem 3.5. Lean proves that the algorithm of Theorem 1 is correct and bounds its operations and the size of its integers, also for computing the number of moves. The bounds count the operations of one program on a tree in rooted form. They don't cover reading the input, capping the number of moves at $n$ or time in bits. That its recursive definitions agree with the usual notions is not proved in Lean. This covers trees, moving the root of a tree, edge rankings, visible ranks, tight hypergraphs, the chosen vertex sets, the subdivision of every edge and stars with subdivided legs. So it is also not proved there that the assumed form of Theorem 3.5, which uses some of these definitions in place of the graph families of the source, agrees with the published wording. The paper proves in an appendix that those families match the chosen vertex sets. No running time is claimed for the algorithms for hypergraphs and forests.

## Credits

Csilla Bujtás, Pakanun Dokyeesun and Sandi Klavžar posed both questions in [Maker-Breaker domination game on trees when Staller wins](https://doi.org/10.46298/dmtcs.10515). That paper characterizes the trees on which Staller needs a given number of moves, and its sufficient condition for hypergraphs is the one whose converse is proved here. Five of the Lean proofs take its Theorem 3.5 as given. Florian Galliot, Sylvain Gravier and Isabelle Sivignon found the exact number of moves for hyperedges of size at most three without cycles, in [Maker-Breaker is solved in polynomial time on hypergraphs of rank 3](https://arxiv.org/abs/2209.12819).

Pilar de la Torre, Raymond Greenlaw and Alejandro Schäffer gave the first [polynomial-time algorithm](https://doi.org/10.1007/BF01189071) for edge rankings of trees, and Tak Wah Lam and Fung Ling Yue a [linear-time one](https://doi.org/10.1007/s004530010076). Krzysztof Onak and Paweł Parys, in [Generalization of binary search](https://doi.org/10.1109/FOCS.2006.32), keep one least set of ranks for each branch of a tree. Jeff Giliberti, MohammadTaghi Hajiaghayi and Changki Yun, in [Parallel edge ranking of trees](https://arxiv.org/abs/2610.12438v2), state this as an allocation of powers of two and prove the rule for the branches of a given tree. Guillaume Bagan, Mathieu Hilaire, Nacim Oijid and Aline Parreau, in [On the parameterized complexity of the Maker-Breaker domination game](https://arxiv.org/abs/2601.08562), proved that deciding whether Staller can win within k moves is W[1]-complete in general with k as the parameter, and fixed-parameter tractable on graphs of bounded treewidth, which include trees. The formal proof uses [Lean](https://lean-lang.org/).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStallerSpeedTrees2026,
  author = {Graham, Peter},
  title = {{Fast Staller wins in the Maker--Breaker domination game on trees, answering the tree case of a question of Bujtás, Dokyeesun and Klavžar}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/staller-speed-trees-v2/results/staller-speed-trees}},
  doi          = {10.5281/zenodo.25718511}
}
```
