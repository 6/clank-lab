# Tiling the plane with two connected polyominoes is undecidable

[![Checks](https://github.com/6/clank-lab/actions/workflows/two-polyomino-tiling.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/two-polyomino-tiling.yml)

A [polyomino](https://en.wikipedia.org/wiki/Polyomino) is a shape made of squares of a grid, and it is connected if it hangs together along edges. Given two such shapes, can copies of them cover the whole plane without gaps or overlaps? We show that no computer program can answer this correctly for every pair, where copies stay on the grid and may be turned by quarter turns and flipped. One of the two shapes can even be fixed: 14 squares in the shape of the letter I. Erik Demaine and Stefan Langerman listed the question for two connected polyominoes as open in December 2026, when they proved the same for one shape that may consist of separate pieces. Our proof builds on work of Jack Stade, who proved it for two polygons.

The question for one connected polyomino stays open. We do not treat tilings in which shapes may not be flipped, or may lie off the grid.

Checked in Lean from the definitions, with compiled evaluation; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25673460](https://doi.org/10.5281/zenodo.25673460)

## Abstract

We prove that no algorithm decides, given two connected polyominoes, whether their copies tile the plane, where copies are placed on the square grid and may be turned by quarter turns and reflected. One of the two polyominoes can be fixed: it has 14 cells and the shape of the letter I. This answers a question of Demaine and Langerman for this kind of tiling. The proof adapts Stade's theorem that tiling with one hexagonal stick under matching rules is undecidable. We replace the stick by a rectangle whose matching rules force its copies into rows, and then turn the rules into bumps and dents, as Stade and Kim did for other tiles. The theorem is proved in the proof assistant Lean, where Berger's theorem on Wang tiles comes from a library whose proof uses compiled evaluation.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the figure and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

The main results replayed are `oneGiven_explicit_of_wang`, where one shape is the fixed letter I, and `bothGiven_explicit_of_wang`, where both shapes are given. Both are in [Main.lean](lean/Main.lean), with the negation written out. Each assumes Berger's 1966 theorem that no algorithm decides whether a finite set of Wang tiles tiles the plane. The theorems `oneGiven` and `bothGiven`, which the paper names, do not assume it. They take it from the library `lean-wang`, whose proof evaluates finite checks with compiled code. The replay does not repeat those checks, so `oneGiven` and `bothGiven` also rely on the Lean compiler.

Install [elan](https://github.com/leanprover/elan), then run the following commands from this folder. They need about 8 GB of disk and 3 GB of memory. Allow several minutes for the Mathlib download and 15 to 40 minutes for the build, most of it for the library `lean-wang`.

```sh
cd lean
lake exe cache get
lake build
```

The build also checks the two statements, small examples of the definitions and the axioms. The definitions and the statements are in [Challenge.lean](lean/Challenge.lean), and the [Lean notes](lean/README.md) describe the other files and say where compiled evaluation is used. Lean does not check that the definitions agree with the usual ones, which the paper discusses in Section 4.

## Credits

The question is from Erik Demaine and Stefan Langerman. The proof builds most on Jack Stade's paper "Two tiling is undecidable". Its reduction from Wang tiles to tilings by one stick with matching rules, and its use of bumps, dents and a small extra tile, are adapted here to the square grid. Yoonhu Kim had shown how to replace matching rules between polyominoes by bumps and dents with one extra polyomino when shapes may be turned but not flipped. Kim and Stade each proved that tiling with three connected polyominoes is undecidable. The starting point is Robert Berger's 1966 theorem on Wang tiles.

The formal proof uses Lean and its library Mathlib, Stade's library `stick-tiling-lean` for his reduction, and the library `lean-wang` of Demaine and Langerman for Berger's theorem.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTwoPolyominoTiling2026,
  author       = {Graham, Peter},
  title        = {{Tiling the plane with two connected polyominoes is undecidable}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/two-polyomino-tiling-v1/results/two-polyomino-tiling}},
  doi          = {10.5281/zenodo.25673460}
}
```
