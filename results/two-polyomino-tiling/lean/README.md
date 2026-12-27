# Lean proof

The project uses Lean 4.31.0, the version that its two libraries use. Run `lake exe cache get` and then `lake build`
in this folder.

| File | Content |
|---|---|
| `Challenge.lean` | The definitions of a polyomino, a copy and a tiling, and the two statements. It uses only Mathlib. |
| `RowsForced.lean` | In a tiling by one `2 × 2m` rectangle, the matching rules force rows (`rows_forced`). |
| `Encoding.lean` | With further rules, such a tiling exists exactly when Stade's conditions on the gaps can be met (`tiles_iff_gapAssign`). |
| `Undecidable.lean` | The join with Stade's library: a set of Wang tiles tiles the plane exactly when its rectangle does (`SquareStick.reduction`). |
| `Filler.lean` | Bumps, dents and the letter I. Opposite every spot of a copy there is a spot of another copy (`Prof.Tl.opposite`), and all copies lie on one coarse grid (`Grd.tile_iff`). |
| `Sticks.lean` | Bumps and dents for the rules of the rectangle (`Grd.bumps_iff`, `Grd.stick_iff`). |
| `Reduction.lean` | The polyomino as a computable list of cells (`TwoPoly.poly_computable`), and the reduction from Wang tiles (`TwoPoly.poly_iff`). |
| `Main.lean` | The theorems `oneGiven` and `bothGiven`, and `oneGiven_of_wang` and `bothGiven_of_wang`, in which the undecidability of Wang tiling is a hypothesis. |
| `Check.lean` | The statements written out, small examples of the definitions, and the axioms used. |

`oneGiven_of_wang` and `bothGiven_of_wang` use the axioms `propext`, `Classical.choice` and `Quot.sound`. In `oneGiven` and
`bothGiven` the hypothesis comes from [lean-wang](https://github.com/edemaine/lean-wang), whose proof evaluates finite checks
with `native_decide`. Each such check adds an axiom with `native_decide` in its name, which stands for trust in the Lean
compiler. No other axiom is used, and no file in this folder uses `native_decide`.

The libraries are fixed by commit in `lakefile.toml` and `lake-manifest.json`: Mathlib, `lean-wang` and Stade's
[stick-tiling-lean](https://github.com/JackStade/stick-tiling-lean), both under the Apache License 2.0.
