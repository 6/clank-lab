# Wiener index minimization can require cyclic orientations

[![Checks](https://github.com/6/clank-lab/actions/workflows/kst-wiener-acyclic-orientation.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/kst-wiener-acyclic-orientation.yml)

Turn every edge of a graph into a one-way link. The [directed Wiener index](https://arxiv.org/pdf/2303.11405v1) adds up the lengths of the shortest trips between ordered pairs of vertices, counting an unreachable destination as zero. Martin Knor, Riste Škrekovski and Aleksandra Tepeh conjectured in [2016](https://doi.org/10.1016/j.amc.2015.10.033) that some choice of directions minimizes this sum and contains no directed cycle. We give a graph on 9,042 vertices whose best acyclic orientation has index 8,161,011, compared with 8,160,857 for the unrestricted minimum. Every orientation attaining the lower value has a directed triangle. The construction extends Pomirleanu Vlad-Andrei’s method of attaching independent sets to path suffixes. [Path construction](https://github.com/sparklesviii23/solved-conjectures/blob/18dca2ad637ddf378d5016d7570d2eb33400955b/results/graph-theory/forced-path/paper.pdf)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25140133](https://doi.org/10.5281/zenodo.25140133)

## Abstract

Knor, Škrekovski and Tepeh conjectured that every graph has an acyclic orientation attaining its minimum directed Wiener index. The index sums shortest directed path lengths over ordered vertex pairs, with unreachable pairs contributing zero. We construct a connected graph on 9,042 vertices whose minimum over all orientations is 8,160,857 and whose minimum over acyclic orientations is 8,161,011. A large complete bipartite subgraph fixes the direction of every edge outside one triangle, up to reversal of all arcs, whenever the index is at most the acyclic minimum. Directing the triangle as a cycle lowers the index by 154, so every unrestricted minimizer contains a directed triangle. The construction adapts Pomirleanu Vlad-Andrei’s path attachments from results on the neighboring Fang–Gao questions about long directed paths and graph colorings. Lean checks the forcing argument and verifies shortest distance labels that give both exact sums. An independent Floyd–Warshall calculation reproduces the distance tables.

This work has not yet been reviewed by experts. The proof, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean with [elan](https://github.com/leanprover/elan) and have Python 3.10 or newer on your path. The build uses the Lean standard library and takes about a minute on a machine with 4 GB of memory.

```sh
cd lean
lake build
sh ../checks/check.sh
```

The [Lean notes](lean/README.md) map the statements and proof to their modules. The [certificate instructions](checks/README.md) cover the two corruption checks and replay in the independent Tenet JVM kernel. Figure 1 in the [paper](paper/paper.pdf) shows the core graph.

## Credits

Martin Knor, Riste Škrekovski and Aleksandra Tepeh formulated the acyclicity conjecture in *Some remarks on Wiener index of oriented graphs* and listed it in both surveys. Yibin Fang and Yubin Gao used the excess over the edge count to study minimum orientations. They showed that an optimal vertex coloring need not induce a minimum orientation and posed the questions about forcing long directed paths and separating from every coloring with a prescribed palette. [Conjecture 11](https://www.math.sk/knor/PREP/p094.pdf#page=8) · [Conjecture 8.7](https://doi.org/10.26493/1855-3974.795.ebf) · [Conjectures 16, 19 and 20](https://arxiv.org/pdf/2303.11405v1) · [Fang–Gao](https://doi.org/10.1016/j.dam.2017.07.007)

Pomirleanu Vlad-Andrei’s November constructions for Fang and Gao’s questions supplied the path attachments and the three-step forcing argument. Here the attachments use ranks on a core with a triangle whose edges remain free. The December preprint gives a common construction that forces the path and achieves any prescribed gap for a fixed palette. Mark Vladimir Prizmic proved acyclicity of every minimum orientation for subcubic graphs of girth at least five. Lean supplies the formal language and kernel, and Tenet JVM independently replays the exported proof. [November construction](https://github.com/sparklesviii23/solved-conjectures/blob/18dca2ad637ddf378d5016d7570d2eb33400955b/results/graph-theory/coloring-gap/paper.pdf) · [December preprint](https://www.alphaxiv.org/abs/2612.directed-paths-wiener-index-coloring-gaps.pdf) · [Prizmic](https://github.com/markprizmic1-source/preprints/blob/49e6a38bb79c3197819ab6bc2397494849ea8232/wiener-orientations/wiener_orientations.pdf)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamKstWienerAcyclicOrientation2026,
  author = {Graham, Peter},
  title = {{Wiener index minimization can require cyclic orientations}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/kst-wiener-acyclic-orientation-v1/results/kst-wiener-acyclic-orientation}},
  doi          = {10.5281/zenodo.25140133}
}
```
