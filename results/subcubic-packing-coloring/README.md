# Every connected subcubic graph except the Petersen graph is (1,2,2,2,2,2)-packing colorable

[![Checks](https://github.com/6/clank-lab/actions/workflows/subcubic-packing-coloring.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/subcubic-packing-coloring.yml)

Take a network in which every point has at most three links. We want to give each point one of six colors, and some colors may go unused. Points of the first color may not be linked to each other. Any two different points that share one of the other five colors must be at least three steps apart. The [Petersen graph](https://en.wikipedia.org/wiki/Petersen_graph), a famous network of ten points, cannot be colored this way. In a 2016 paper on [packing colorings](https://en.wikipedia.org/wiki/Packing_coloring), Nicolas Gastineau and Olivier Togni proved that one more color is always enough, and asked whether the Petersen graph is the only connected exception. We prove that it is. The proof was checked by computer, assuming a published theorem of Alexandr Kostochka and Matthew Yancey on the number of edges in graphs that barely fail to be colorable.

Written proof, with Lean assuming a theorem on critical graphs; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25716872](https://doi.org/10.5281/zenodo.25716872)

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

Not covered: the counts in Appendix G (search steps, search states, marked graphs and their numbers of vertices), which come from the recorded search, steps inside the printed proofs where Lean takes another route, and the theorem of Kostochka and Yancey, which Lean assumes.

## Abstract

We prove that the vertices of every finite simple connected graph of maximum degree at most three, other than the Petersen graph, can be partitioned into an independent set and five sets, some possibly empty, in each of which any two distinct vertices are at distance at least three; that is, the graph is (1,2,2,2,2,2)-packing colorable. This answers a question of Gastineau and Togni, who proved the statement with six such sets, and proves, for connected graphs, a conjecture made by Liu and Wang and by El Zein and Mortada, who settled special cases. In a smallest counterexample, we choose a maximal independent set whose removal leaves the most vertices of degree one, join any two distinct remaining vertices at distance at most two in the original graph, and take a minimal set of them whose induced subgraph is not 5-colorable. Exchange arguments and the density bound of Kostochka and Yancey for color-critical graphs leave finitely many possibilities for this subgraph, each with at most 26 vertices. In each, a computer search finds a nonempty set of vertices that can always be colored last, a contradiction. The proof is checked in Lean, assuming the theorem of Kostochka and Yancey.

This work has not yet been reviewed by experts. The ideas, proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run the following from this folder. The build needs about 16 GB of memory and takes about 11 minutes on two cores after the Mathlib download.

```sh
cd lean
lake exe cache get
lake build
```

[Challenge.lean](lean/Challenge.lean) states the theorem and the theorem of Kostochka and Yancey that it assumes. [Checks.lean](lean/Checks.lean) compares the proof with this statement and lists its axioms. The [guide to the Lean files](lean/README.md) gives the Lean theorem behind each lemma of the paper.

## Credits

Nicolas Gastineau and Olivier Togni posed the question in [their paper on packing colorings of cubic graphs](https://doi.org/10.1016/j.disc.2016.04.017) and proved the statement with six distance-three colors. Xujun Liu and Yan Wang [conjectured the answer and proved it for planar graphs](https://arxiv.org/abs/2408.12189). Maidoun Mortada and Olivier Togni [settled the case with no two adjacent vertices that, like all their neighbors, have degree three](https://doi.org/10.1016/j.disc.2024.114376). Ayman El Zein and Maidoun Mortada also stated the conjecture, and settled [the case where every vertex of degree three lies on a triangle or a 4-cycle](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p459.pdf) and [further classes](https://doi.org/10.2139/ssrn.6642108). Batoul Tarhini and Olivier Togni [settled cubic Halin graphs](https://doi.org/10.1016/j.dam.2024.02.002). Five colors in all are enough for these graphs, as [Wei Yang and Baoyindureng Wu](https://doi.org/10.1007/s13226-026-00965-z) showed, and for graphs with at most three links at each point in which no point has three pairwise unlinked neighbors, as [Federico Romaniello](https://arxiv.org/abs/2610.33803) showed.

Choosing independent sets extremally and then exchanging vertices is also the method of Xinmin Hou, Xujun Liu and Xiangyang Wang, who [proved that the Petersen graph is the only connected exception](https://arxiv.org/abs/2603.23434) when two color classes only need to be independent and two need distance three, and before them of [Xujun Liu, Xin Zhang and Yanting Zhang](https://doi.org/10.1016/j.disc.2025.114610). The proof rests on the [density theorem of Alexandr Kostochka and Matthew Yancey](https://doi.org/10.1007/s00493-017-3068-3) for color-critical graphs, and the computer search on the [polynomial criterion of Noga Alon and Michael Tarsi](https://doi.org/10.1007/BF01204715) for list colorings. The formal proof is written in Lean with the Mathlib library.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSubcubicPackingColoring2026,
  author = {Graham, Peter},
  title = {{Every connected subcubic graph except the Petersen graph is (1,2,2,2,2,2)-packing colorable}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/subcubic-packing-coloring-v1/results/subcubic-packing-coloring}},
  doi          = {10.5281/zenodo.25716872}
}
```
