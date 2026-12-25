# Divisorial gonality of grids

[![Checks](https://github.com/6/clank-lab/actions/workflows/grid-gonality.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/grid-gonality.yml)

In the [chip-firing game](https://en.wikipedia.org/wiki/Chip-firing_game) on a finite connected graph, chips sit on the vertices. A move chooses a set of vertices and sends one chip out of the set along each edge that leaves it, all at the same time. It is allowed only if no vertex ends with a negative number of chips. The divisorial gonality of the graph is the least number of chips in one starting placement such that, whichever vertex we choose, some sequence of moves (possibly none) leaves a chip on it. Take a [grid](https://en.wikipedia.org/wiki/Lattice_graph), a box of points in any number of dimensions, with $N$ points in all and $L$ points along its longest side. Put one chip on each point of an end layer perpendicular to a longest side. Firing the first layer, then the first two layers together, and so on, sweeps the chips to the other end, so $N/L$ chips are enough. In 2012, Josse van Dobben de Bruyn [conjectured](https://web.archive.org/web/2020id_/https://www.math.leidenuniv.nl/scripties/BachvanDobbendeBruyn.pdf) that no smaller number is. We prove this for all grids. For example, a $3 \times 3 \times 3$ grid needs exactly 9 chips. The proof is a short extension of [our paper on the hypercube](https://doi.org/10.5281/zenodo.25612772), the case in which every side has two points, and most of the argument comes from there. The two-dimensional case and some families in higher dimensions were known before.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25618890](https://doi.org/10.5281/zenodo.25618890)

Theorem 1, Lemma 2 and Lemma 3 are proved in Lean with no cited theorem assumed. The definition in Lean uses the graph Laplacian. That two placements are equivalent there exactly when moves lead from one to the other follows from equation (3) and the proof of Lemma 2.3 of van Dobben de Bruyn and Gijswijt (2020). This fact is cited and is not part of the Lean proof. Lean does not check the statements about earlier work.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; the supporting lemmas' wording was not separately compared.

## Abstract

We prove, with a complete check in Lean, that a grid of any dimension with $N$ vertices, in which the longest side has $L$ vertices, has divisorial gonality $N/L$, as Josse van Dobben de Bruyn conjectured. A move on a graph chooses a set of vertices and sends one chip out of the set along each edge that leaves it, all at the same time; it is allowed only if no vertex ends with a negative number of chips. The divisorial gonality is the least number of chips in one starting placement such that, whichever vertex we choose, some sequence of moves (possibly none) leaves a chip on it. This short extension of our paper on hypercubes, where every side has two vertices, reuses most of its proof. For grids with unequal sides, we prove by a direct induction on the dimension that separating two parts with at least $N/4$ vertices each takes at least $N/L$ edges. In the burning argument, which follows how a fire spreads through the grid, we split a side as evenly as possible.

This work has not yet been reviewed by experts. The proofs, Lean formalization, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The second command downloads a prebuilt Mathlib, several gigabytes on disk. The build then takes about a minute. [Challenge.lean](lean/Challenge.lean) states the results, and [lean/README.md](lean/README.md) matches them with the paper.

## Credits

Josse van Dobben de Bruyn posed the conjecture and proved the upper bound. Maarten Derickx first proved the two-dimensional case (unpublished), and van Dobben de Bruyn and Dion Gijswijt [deduced it from treewidth](https://doi.org/10.5802/alco.124). Ivan Aidun, Frances Dean, Ralph Morrison, Teresa Yu and Julie Yuan [treated](https://doi.org/10.1016/j.dam.2019.10.024) the $2 \times 2 \times n$ grids, and Aidun and Morrison [proved](https://doi.org/10.37236/9307) the case $n = 2$ by a burning argument. Michael Harp, Elijah Jackson, David Jensen and Noah Speeter [introduced the scramble number](https://doi.org/10.1016/j.dam.2021.11.003), which also gives the four-dimensional cube. With it, Marino Echavarria, Max Everett, Robin Huang, Liza Jacoby, Morrison and Ben Weber [proved more families](https://doi.org/10.1016/j.dam.2021.12.009), and Lisa Cenek, Lizzie Ferguson, Eyobel Gebre, Cassandra Marcussen, Jason Meintjes, Morrison, Liz Ostermeyer and Shefali Ramakrishna [settled the five-dimensional cube](https://arxiv.org/abs/2108.09821). Caleshu's repository has an unrefereed [proof for the six-dimensional cube](https://github.com/Caleshu/math-conjectures/blob/59cdccc66a2b021f4e1de295b293583abe95a2a9/Conjectures/GonalityQ6/SIGNED_CUBE_PROOF.md) and reports a computer-assisted [lower bound of 56 for the seven-dimensional cube](https://github.com/Caleshu/math-conjectures/blob/932f01d574cc828dba2ddb9fff29e984db6c4b3a/ResearchNotes/HypercubeGonalityQ7LowerBound56.md). Dean, Everett and Morrison [settled cubes](https://doi.org/10.5614/ejgta.2023.11.2.2) for placements with at most one chip per vertex.

The plan of the proof, and its last step almost unchanged, come from [our hypercube paper](https://doi.org/10.5281/zenodo.25612772), written by models from Google after a first draft of that step by an OpenAI model. Models from Anthropic wrote the extension to grids, its Lean proof and this text. For equal sides, the cut bound is a theorem of [Béla Bollobás and Imre Leader](https://doi.org/10.1007/BF01275667), restated by [Itai Benjamini, David Ellis, Ehud Friedgut, Nathan Keller and Arnab Sen](https://arxiv.org/abs/1311.6958). The burning argument uses Deepak Dhar's algorithm.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamGridGonality2026,
  author = {Graham, Peter},
  title = {{Divisorial gonality of grids}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/grid-gonality-v1/results/grid-gonality}},
  doi          = {10.5281/zenodo.25618890}
}
```
