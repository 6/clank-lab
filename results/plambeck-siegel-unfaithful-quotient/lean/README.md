# Lean 4 formalization

This folder contains a self-contained Lean 4 proof (no Mathlib or external dependencies) of the game-theoretic core of the order-14 unfaithful normal misère quotient theorem.

## Build and check

With Lean 4.34.0 (`lean-toolchain` pins `leanprover/lean4:v4.34.0`), run from this folder:

```sh
lake build
```

The build checks both `UnfaithfulQuotient.lean` and `Challenge.lean` in a few seconds and verifies via `#guard_msgs in #print axioms` that `main_unfaithful_quotient_theorem` and `kernel_projection_collapses_grundy` depend only on the standard Lean axioms `[propext, Quot.sound]` (no `sorry`, no `native_decide`, no `Classical.choice`).

## Files and theorem map

- `UnfaithfulQuotient.lean`: Defines the four-coordinate position type `Pos`, disjunctive addition `add`, legal moves `options`, misère losing predicate `isMisereP`, normal-play Sprague–Grundy function `grundy`, and the 14-state homomorphism `phi : Pos → Fin 14`, and proves:
  - `isMisereP_eq_P14` and `phi_add`: characterizes `isMisereP` across all sums via the 240-vector coordinate reduction;
  - `misere_equiv_B_D`, `grundy_B`, `grundy_D`, `unfaithful_quotient`: proves `B + x` and `D + x` have identical misère outcomes for every `x : Pos` while `grundy posB = 2` and `grundy posD = 1`;
  - `phi_rep14` and `quotient_minimal`: proves all 14 labels are realized and pairwise distinguishable by added contexts;
  - `follower_D_to_BC`, `follower_BC_to_C`, `follower_C_to_B`, `follower_B_to_A`, `follower_A_to_0`: explicit move chain showing `0, A, B, C` are followers of `D`.
- `Challenge.lean`: Proves `mul14_comm`, `mul14_assoc`, `mul14_zero`, `phi_sound_equiv` (equal `phi`-images give equal misère outcomes in every context, giving the upper bound of at most 14 classes), `kernel14_characterization` (`K = {8, 11, 12, 13} = 8 · L`, every element squares to `8`, and `K ∩ P = {8}`), `kernel_projection_collapses_grundy`, and the combined headline theorem `main_unfaithful_quotient_theorem`, with `#guard_msgs in #print axioms` confirming `[propext, Quot.sound]` only.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: Standard Lake project configuration pinning Lean 4.34.0.
