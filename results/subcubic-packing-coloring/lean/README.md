# The Lean proof

`SubcubicPacking.packing_coloring` in [Main.lean](SubcubicPacking/Main.lean) proves `MainStatement` from the hypothesis `KostochkaYanceyStatement`. Both are defined in [Challenge.lean](Challenge.lean). The hypothesis is Theorem 6 of Kostochka and Yancey, *A Brooks-type result for sparse critical graphs*, [doi:10.1007/s00493-017-3068-3](https://doi.org/10.1007/s00493-017-3068-3). It is not proved here. `SubcubicPacking.packing_coloring_iff` adds that the Petersen graph has no such coloring.

`lake build` checks everything with the Lean kernel, including the search. [Checks.lean](Checks.lean) fails to build if the statement changes or if an axiom other than `propext`, `Classical.choice` and `Quot.sound` is used. The build uses Lean 4.34.0 and a fixed version of Mathlib. At most two files of search records are checked at a time.

## From the paper to Lean

The files use a cubic graph with integer-valued functions on its vertices. White vertices have value 1. `paint` is the degree in the graph without the white vertices, so the types Z, E and P are the values 0, 1 and 2.

| Paper | Lean theorem | File |
| --- | --- | --- |
| Theorem 1 | `SubcubicPacking.packing_coloring` | [Main.lean](SubcubicPacking/Main.lean) |
| Lemma 2(a) | `SubcubicPacking.Least.nbrs` | [Minimal.lean](SubcubicPacking/Minimal.lean) |
| Lemma 2(b) | `SubcubicPacking.Least.square` | [NoSquare.lean](SubcubicPacking/NoSquare.lean) |
| Lemma 2(c) | `SubcubicPacking.Least.triangles` | [Minimal.lean](SubcubicPacking/Minimal.lean) |
| Lemma 3(a) | `SubcubicPacking.Paper.basic_a` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 3(b) | `SubcubicPacking.Paper.basic_b` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 4(a) | `SubcubicPacking.Paper.IsCore.core_a` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 4(b) | `SubcubicPacking.Paper.IsCore.core_b` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 4(c) | `SubcubicPacking.Paper.IsCore.core_c` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 5(a) | `SubcubicPacking.Paper.IsCore.inactive_a` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 5(b) | `SubcubicPacking.Paper.IsCore.inactive_b` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 6 | `SubcubicPacking.Paper.IsCore.pp` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 7(a) | `SubcubicPacking.Paper.IsCore.share_a` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 7(b) | `SubcubicPacking.Paper.IsCore.share_b` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 7(c) | `SubcubicPacking.Paper.IsCore.share_c` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 8(a) | `SubcubicPacking.Paper.adjacent_a` | [Lemmas89.lean](SubcubicPacking/Lemmas89.lean) |
| Lemma 8(b) | `SubcubicPacking.Paper.adjacent_b` | [Lemmas89.lean](SubcubicPacking/Lemmas89.lean) |
| Lemma 8(c) | `SubcubicPacking.Paper.adjacent_c` | [Lemmas89.lean](SubcubicPacking/Lemmas89.lean) |
| Lemma 9 | `SubcubicPacking.Paper.zzz` | [Lemmas89.lean](SubcubicPacking/Lemmas89.lean) |
| Lemma 10 | `SubcubicPacking.Least.noClique` | [Final.lean](SubcubicPacking/Final.lean) |
| Lemma 11 | `SubcubicPacking.Paper.density` | [PaperLemmas.lean](PaperLemmas.lean) |
| Proposition 12 | `SubcubicPacking.Paper.rows` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 13 | `SubcubicPacking.Paper.config` | [PaperLemmas.lean](PaperLemmas.lean) |
| Lemma 14 | `SubcubicPacking.Paper.reducible` | [PaperLemmas.lean](PaperLemmas.lean) |
| Proposition 15 | `SubcubicPacking.Paper.finite` | [PaperLemmas.lean](PaperLemmas.lean) |
| Proposition 16 | `SubcubicPacking.petersen_not_packing` | [Main.lean](SubcubicPacking/Main.lean) |

[PaperLemmas.lean](PaperLemmas.lean) and [Lemmas89.lean](SubcubicPacking/Lemmas89.lean) state 20 of these as the paper does and derive them from the other files. The last theorem of the first file, `SubcubicPacking.Paper.no_counterexample`, combines them into the proof that there is no smallest counterexample. Its definitions follow the paper: `Setting` is the graph with its chosen independent set, `IsCore` a core, `IsMin` the minimal set K, `Config` a configuration and `Reducible` a reducible set.

[PrintedTable.lean](SubcubicPacking/PrintedTable.lean) checks Table 1 of the paper. `Patch.printed` lists its 26 rows, and `Patch.printed_fits` proves that each printed coloring is proper and fits the colors of the links. `Patch.printed_one`, `Patch.printed_two`, `Patch.printed_three` and `Patch.printed_changed` prove that every pattern that can occur is printed, up to the names of the positive colors and the order of the links. The proof of Lemma 10 uses another table, in [PatchTable.lean](SubcubicPacking/PatchTable.lean).

The search is defined in [PackingSearch.lean](PackingSearch.lean). `Search.check_sound` in [Finish.lean](SubcubicPacking/Finish.lean) proves that a record accepted by `Search.check` leaves no configuration. The records are in `SubcubicPacking/Records1.lean` to `Records16.lean`, and the 218 marked graphs in [Patterns.lean](SubcubicPacking/Patterns.lean). `Crit.none` in [Counts.lean](SubcubicPacking/Counts.lean) joins the counting step to the search, and `Least.false` in [Final.lean](SubcubicPacking/Final.lean) completes the proof for a smallest counterexample.
