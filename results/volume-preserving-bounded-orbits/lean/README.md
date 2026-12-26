# Lean 4 formalization

A proof of Theorem 1 of the paper in Lean 4.34.0 with Mathlib. No cited theorem is assumed. The only axioms are `propext`, `Classical.choice` and `Quot.sound`, and `Challenge.lean` contains guards that fail the build if this changes.

```sh
lake exe cache get
lake build
```

## Statements

[Challenge.lean](Challenge.lean) states the results with Mathlib's own definitions only.

| Paper | Lean |
| --- | --- |
| Theorem 1 | `Challenge.uniformly_bounded_orbits` |
| The remark after it: the constant can be any positive number | `Challenge.arbitrarily_small_orbits` |

The divergence of `V` at `p` is the trace of the derivative `fderiv ℝ V p`. An orbit is a curve `γ : ℝ → ℝ³` with `HasDerivAt γ (V (γ t)) t` for every real `t`. The distance is Euclidean.

Two statements of the paper are not in Lean: that the field generates a smooth flow (a standard theorem on differential equations), and that this flow preserves volume (Liouville's theorem). The paper cites both.

## Where the steps are

A *plug field* is called `Slab` in the files. `Real U G` says that some plug over the region `U` sends an orbit entering at `w` only to exits `w'` with `G w w'`, or traps it.

| File | Content |
| --- | --- |
| [Basic](Scottish110/Basic.lean) | divergence, existence and uniqueness of orbits |
| [Slab](Scottish110/Slab.lean) | plugs: stacking, rescaling, area-preserving changes of coordinates |
| [Profile](Scottish110/Profile.lean), [Singular](Scottish110/Singular.lean) | the half-turn of a disk (`half_turn`) |
| [Band](Scottish110/Band.lean) | half-turns of long bands |
| [Comb](Scottish110/Comb.lean) | commutators of half-turns, and the translation of the strip by 3 (`real_shift`) |
| [Lens](Scottish110/Lens.lean) | the corrections inside the sectors (`real_lens`) and the full map of the strip (`real_total`) |
| [Frame](Scottish110/Frame.lean) | the lines and the gates |
| [Field](Scottish110/Field.lean) | the field on space |
| [Orbits](Scottish110/Orbits.lean) | the bound on orbits (`orbit_bounded`) |
| [Claim](Scottish110/Claim.lean) | the theorem in Euclidean coordinates |
