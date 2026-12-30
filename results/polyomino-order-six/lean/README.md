# Lean proof

This project uses Lean 4.34.0 with no external dependencies (no Mathlib). Run `lake build` in this folder to check both `Order6` and `Challenge` in a few seconds.

| File | Content |
|---|---|
| `Order6.lean` | Definitions of grid adjacency (`Adj`), edge-connectedness (`Connected`), hole-freeness (`HoleFree`, edge-connectedness of $\mathbb{Z}^2 \setminus S$ via `ComplReachable`), exact bounding boxes (`BoundingBox`), the dihedral group $D_4$ (`Sym`) and its rotation subgroup (`Sym.isRotation`), lattice isometries (`GridIso`), $k$-copy rectangle tilings (`Tiling`), the $38$-cell staircase polyomino `P38` with height characterization `p38_mem_iff`, the six-copy rotation tiling of $R(12, 19)$, and the exclusion of all $k$-copy tilings for $1 \le k \le 5$. |
| `Challenge.lean` | Short statement file restating all headline theorems directly for `P38` (`theorem_1_i`, `theorem_1_ii`, `theorem_1_iii`, `theorem_1_p38`, `theorem_1_exists`) with small sanity checks on the definitions and enforced `#guard_msgs` axiom checks. |

The combined theorem `Order6.p38_order_six` (and its existential form `Order6.exists_order6_polyomino`, witnessed by `P38`) proves directly for `P38`:

- `p38_part_i`: `P38.Nodup`, `P38.length = 38`, `Connected P38`, `HoleFree P38`, `BoundingBox P38 12 5`, and non-rectangularity (`p38_non_rectangular`), with `p38_mem_iff` matching `P38` to the staircase formula `0 ≤ x < 12 ∧ 0 ≤ y < colHeight x`;
- `p38_tiles_12x19_rotations`: a six-copy pure-rotation tiling of $R(12, 19)$;
- `p38_no_tiling_lt_6`: nonexistence of any $k$-copy tiling of any rectangle $R(a, b)$ for $1 \le k \le 5$ under all eight symmetries of $D_4$ (covering all 17 factor rectangles).

Both files use zero `sorry` and zero `native_decide`. The `#guard_msgs in #print axioms` commands at the end of `Order6.lean` and `Challenge.lean` fail `lake build` unless every headline theorem depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Reading "free and one-sided order 6" as a minimum follows in words from `p38_tiles_12x19_rotations` and `p38_no_tiling_lt_6`, and the correspondence between the Lean definitions and Section 1 of the paper is checked by inspection rather than inside Lean.
