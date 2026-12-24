# Lean 4 formalization

This folder contains a standalone Lean 4.34.0 proof of Theorem 1, Lemma 2, and Lemma 3 from the paper, with no external dependencies (in particular, without Mathlib), no `sorry`, and no custom axioms.

## Building and checking

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake build
```

Because there are no external dependencies, `lake build` compiles both `HypercubeGonality.lean` and `Challenge.lean` in a few seconds and checks all theorem statements, sanity checks, and `#guard_msgs` axiom guards.

The compiled proof replays from scratch in Lean's kernel (`leanchecker --fresh`) and is accepted by the independent checker `nanoda` 0.4.33.

## Paper statements in Challenge.lean

All public entry points live in [Challenge.lean](Challenge.lean) (namespace `Challenge`):

| Paper statement | Lean declaration | Axioms |
| --- | --- | --- |
| Theorem 1 ($\mathrm{gon}(Q_n) = 2^{n-1}$) | `Challenge.hypercube_gonality` | `propext`, `Classical.choice`, `Quot.sound` |
| Lemma 2 (Edge isoperimetry and cut dichotomy) | `Challenge.edge_isoperimetry_and_dichotomy` | `propext`, `Quot.sound` |
| Lemma 3 (Weighted burning closure) | `Challenge.weighted_burning_closure_lemma` | `propext`, `Classical.choice`, `Quot.sound` |

## Definitions and bridge theorems in HypercubeGonality.lean

All definitions and proofs live in [HypercubeGonality.lean](HypercubeGonality.lean) (namespace `HypercubeGonality`):

- Graph and hypercube primitives: `Vertex n := Fin n → Bool`, `vcons`, `vertEqb`, `flip`, `adj`, `allVerts`, `cardCube`, `inDeg`, `bdy`.
- Chip-firing and divisor primitives: `Divisor n := Vertex n → Int`, `Effective`, `deg`, `lap`, `LinearEquiv`, `delta`, `HasPositiveRank`.
- Bridge theorems verifying agreement with standard textbook definitions (van Dobben de Bruyn and Gijswijt, Sections 2 and 4):
  - `sumCubeInt_eq_list_sum` (with `length_allVerts`, `nodup_allVerts`, `mem_allVerts`): identifies `deg D` with the sum of $D(v)$ over all $2^n$ distinct vertices of $`\{0, 1\}^n`$.
  - `lap_eq_deg_mul_sub`: proves $(\Delta f)(u) = n f(u) - \sum_{i} f(\mathrm{flip}(u, i))$.
  - `hasPositiveRank_iff_div1` (with `effective_deg_one_eq_delta`): equates `HasPositiveRank D` to the existence of an effective divisor linearly equivalent to $D - D'$ for every effective degree-1 divisor $D'$.
- Main proof components:
  - `edge_isoperimetric` and `cut_dichotomy` (Lemma 2, using `isoBound`, `isoBound_symm`, `isoBound_step`, `bdy_succ`, `symmDiff_ge_sub`).
  - `burnStep`, `burnIter`, `burnClosure`, `burnClosure_minimal`, `bdy_burnClosure_le`, `burnClosure_subcube_le`, and `weighted_burning_closure` (Lemma 3).
  - `level_set_bdy_le`, `adj_diff_le_deg`, `NormScript`, `exists_median_norm`, `normScript_max`, `normScript_bounded`, `exists_max_norm_script`, and `canonical_small_closures` (maximum-script representative with small burning closures).
  - `hypercube_gonality_upper`, `hypercube_gonality_lower`, and `van_dobben_de_bruyn_gijswijt_hypercube_gonality` (Theorem 1).
