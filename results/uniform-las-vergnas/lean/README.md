# Lean formalization

This is a self-contained Lean 4 package (pinned in `lean-toolchain` to Lean 4.34.0, with no external dependencies and no Mathlib). Building it with `lake build` compiles all proofs, runs the small unit tests in `Challenge.lean`, and checks with `#guard_msgs` that every headline theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no external mathematical axioms.

## Module map

| File | Role |
| --- | --- |
| `Core.lean` | Abstract `Board`, `Flag`, normalized replacement matrix `D`, `Flat`, `Covers`, `Rows`, `Factor`, `join`, and abstract reduction `main_of_inputs`. |
| `Product.lean` | `products`: joining two copies of a flag with any weight matrix preserves `Flag` (regularity, ordinary GP, adjacent GP). |
| `Blocks.lean` | Four-block formulas for `D` under `join`, `coverStep` (profile propagation), and `endStep` (size-5 row-constancy test). |
| `Obstruction.lean` | `obstruction`: on a 48-element flag satisfying the `upper` profile bound and the size-5 row test, no 53-subset of its unweighted self-join admits a rank-1 factorization `Factor`. |
| `Grids.lean` | Concrete weight grids `w1` (13×13) and `w2` (25×25), kernel-decided checks `grid1`, `grid2`, `boundary`, and `construction`. |
| `Seed.lean`, `SeedProof.lean`, `Checks.lean` | Concrete 12-element seed flag (`4,096` signs encoded in `signBits`) and kernel-decided verification (`checked`, `goodSeed`, `seedGap`) of all ordinary/adjacent GP relations and the empty size-3 profile. |
| `SetLaws.lean`, `Permutation.lean`, `Flip.lean` | Order-independence of 3-term GP (`anyOrder`) and necessity of rank-1 factorization for a single-basis sign flip (`factor_of_flip`). |
| `Main.lean` | `example96` and `noMutation` in internal eight-mask coordinates. |
| `Simplex.lean` | Optional helper module defining `OppositeVertices` and proving `noSimplex` (not used in the paper's proof of Theorem 1 or Connecting step 1). |
| `Labels.lean`, `Uniform.lean` | Order-preserving bijection `layout` between `Fin 96 → Bool` and `example96`, and `LV.counterexample`. |
| `Challenge.lean` | Self-contained headline statement `Challenge.uniform_no_mutation`, direct wrapper theorems matching every lemma and proposition of the paper (`factor_D_of_flip`, `four_blocks`, `block_constancy`, `block_rows_size5`, `seed_flag_and_gap`, `prop_grid_F`, `prop_grid_G`, `prop_rows_G`), unit tests, and `#guard_msgs` axiom checks. |

## Building

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
lake build
```

A clean build takes about one minute on a single core. The exported proof of `LV.counterexample`, `LV.noMutation`, and `LV.noSimplex` from the core modules (3,125 declarations; `Challenge.uniform_no_mutation` is a definitional alias of `LV.counterexample`) also passed independent kernel replay with `lean4export` and `nanoda`.
