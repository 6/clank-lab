# Lean proof

The project uses Lean 4.34.0 and Mathlib v4.34.0. Run `lake exe cache get` and then
`lake build` in this folder.

| File | Content |
|---|---|
| `Challenge.lean` | The definitions of an upward planar drawing and of an upward book embedding, and the statement of the theorem. It uses only Mathlib. |
| `Disks.lean` | The combinatorial induction. Disks are built from changes of a boundary path, and a layout of the disk for level `k` uses more than `k` pages. |
| `Sweeps.lean` | The same result for finite sequences of path replacements, `Upward.no_constant`. |
| `Drawing.lean` | Every such sequence is drawn in the plane, and a book embedding of the resulting digraph gives a layout of the sequence (`UpwardBooks.realize`). |
| `Main.lean` | The theorem `UpwardBooks.upwardPlanar_pages_unbounded` and its restatement `UpwardBooks.no_constant_number_of_pages`. |
| `Paper.lean` | The numbered statements of the paper for lists of vertices and digraphs. Definition 2 is `IsSweep` and `sweepDigraph`, Lemma 3 `sweepDigraph_upwardPlanar`, the digraphs of Section 3 `D`, Proposition 4 `D_pages` and Lemma 5 `paths_of_length_two`. |
| `Check.lean` | The statement written out in full, small examples of the definitions, and the axioms used. |

The theorem states that for every natural number `p` there are a number `n` and a
digraph on `Fin n` that has an upward planar drawing and no upward book embedding on
`p` pages. The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
