# Upward planar digraphs have unbounded page number

[![Checks](https://github.com/6/clank-lab/actions/workflows/upward-planar-pages.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/upward-planar-pages.yml)

A network of one-way links is upward planar if it can be drawn without crossings so that every link rises. In a [book embedding](https://en.wikipedia.org/wiki/Book_embedding) the points lie on the spine of a book and each link lies on one page, again without crossings. For a [directed graph](https://en.wikipedia.org/wiki/Directed_graph) every link must go forward along the spine. Richard Nowakowski and Andrew Parker asked in 1989 whether a fixed number of pages is enough for all planar ordered sets, and the question was later stated for all upward planar digraphs. We show that no fixed number of pages is enough for upward planar digraphs. The construction adapts one of Paul Jungeblut, Laura Merker and Torsten Ueckerdt for digraphs that need not be upward planar.

We do not settle the question for planar ordered sets.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25579830](https://doi.org/10.5281/zenodo.25579830)

The theorem and the paper's three supporting statements (Lemma 3, Proposition 4 and Lemma 5) are proved in Lean and replayed by the Lean kernel. Two things are not: the comparison of the Lean definitions with the usual ones, and the remark on transitive arcs in Section 3. An independent AI reader compared the main result's wording with its Lean statement.

## Abstract

We prove that for every positive integer $p$ there is a finite upward planar digraph that has no book embedding with $p$ pages in which every arc points forward along the spine. This answers in the negative the question whether upward planar digraphs have bounded page number, which goes back to Nowakowski and Parker, who asked it for planar posets. The narrower question for planar posets, whose digraphs have no transitive arcs, is not settled here. The proof adapts an induction that Jungeblut, Merker and Ueckerdt used for acyclic digraphs of treewidth two. The new ingredient is a gadget that contains three copies of the digraph from the previous step. The theorem, including the existence of the upward planar drawings, is proved in the proof assistant Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the figure and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan), then run the following commands from this folder. Allow several minutes for the Mathlib download and about a minute for the build.

```sh
cd lean
lake exe cache get
lake build
```

The build also checks the statement, small examples of the definitions and the axioms. Lean also proves the paper's three supporting statements, Lemma 3, Proposition 4 and Lemma 5, each as a theorem of its own in [Paper.lean](lean/Paper.lean). Section 5 of the paper compares the Lean definitions with the usual ones; Lean checks neither that comparison nor the remark in Section 3 that every digraph we construct contains a transitive arc. The definitions and the statement are in [Challenge.lean](lean/Challenge.lean), and the [Lean notes](lean/README.md) describe the other files.

## Credits

Richard Nowakowski and Andrew Parker asked whether the page numbers of planar ordered sets are bounded. Lenwood Heath, Sriram Pemmaraju and Ann Trenk extended the study to acyclic digraphs, and Fabrizio Frati, Radoslav Fulek and Andres Ruiz-Vargas credit them with the question for all upward planar digraphs, as do Martin Nöllenburg and Sergey Pupyrev. Jungeblut, Merker and Ueckerdt credit that question to Nowakowski and Parker. The papers by Nöllenburg and Pupyrev and by Jungeblut, Merker and Ueckerdt state it as an open problem.

The proof builds most on the proof by Jungeblut, Merker and Ueckerdt that directed acyclic 2-trees, which need not be upward planar, have unbounded page number. It follows their induction, in which many nested arcs all cross every arc of a set of pairwise crossing arcs. The planar gadget, which contains three copies of the digraph from the previous step, is new here. The formal proof uses Lean and its library Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUpwardPlanarPages2026,
  author       = {Graham, Peter},
  title        = {{Upward planar digraphs have unbounded page number}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/upward-planar-pages-v1/results/upward-planar-pages}},
  doi          = {10.5281/zenodo.25579830}
}
```
