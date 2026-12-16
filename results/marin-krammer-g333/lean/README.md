# Lean 4 formalization for Marin's Conjecture 6.3 on G(3,3,3)

This directory is a standalone Lake project pinned to Lean `v4.19.0` and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Build and check

From this directory, fetch the Mathlib olean cache and build the full proof and statement checks:

```sh
lake exe cache get
lake build
```

`Challenge.lean` imports `Faithful333.lean`, restates the headline theorem `Marin.Paths.faithful333`, and checks with `#guard_msgs in #print axioms` that it depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

- `Challenge.lean` — entry point restating the headline theorem and checking axioms.
- `Faithful333.lean` — composes `bmr_exists` and `via_independent` to prove `Marin.Paths.faithful333`.
- `Discs.lean`, `Based.lean`, `Descent.lean`, `Marking.lean` — hyperplane complement `X`, quotient `Y cubic = X / G(3,3,3)`, fundamental group `B cubic`, and Marin's residue endomorphisms `residues m`.
- `Picard.lean`, `ArcFlow.lean`, `Pencil.lean`, `BallFrame.lean`, `Overlap.lean`, `FrameGrid.lean`, `PathIndependence.lean` — flatness, radial local frames, overlap agreement, Lebesgue-grid homotopy invariance, and continuous path independence (`independent`).
- `Radial.lean`, `DiscRec.lean`, `SymFrame.lean`, `RegularDisc.lean` — regular formal gauge on a normal disk and local conjugacy of the positive half-turn.
- `FiniteSheets.lean`, `TwoCovers.lean`, `Avoid.lean`, `DiscKill.lean`, `Schreier.lean`, `SharpInput.lean` — Reidemeister–Schreier reduction in `B_4`, polynomial coordinate avoidance, and surjection from the Corran–Picantin presentation (`bmr_exists`).
- `Rigidity.lean`, `OrbitColumns.lean`, `Transfer.lean`, `Specialize.lean` — orbit-basis rigidity identifying Marin's monodromy with the explicit two-parameter model and Vandermonde specialization over `ℂ((h))` for `m ∈ ℂ \ ℚ`.
- `Endpoint.lean` through `Final.lean`, `Sparse.lean`, `Inputs.lean`, `Tables.lean`, `Links.lean`, `Integral.lean`, `Edges.lean`, `ModelChecks.lean` — dual Garside normal form (Bessis–Corran), polynomiality after conjugation by `H`, evaluation at `u = 0`, and the parity-sensitive positivity induction separating all nonempty left-weighted words.

The formal proof has also been independently exported and replayed through the Nanoda kernel checker using only the three standard axioms.

## Further credits

The Lawrence–Krammer representation was introduced by Ruth J. Lawrence (1990), and linearity of classical braid groups and finite-type Artin groups via this representation is due to Daan Krammer (2000, 2002), Stephen Bigelow (2001), Arjeh M. Cohen and David B. Wales (2002), and François Digne (2003). The dual Garside structure of $B(e,e,r)$ is due to David Bessis and Ruth Corran (2006), and the foundational topological theory of complex braid groups is due to Michel Broué, Gunter Malle, and Raphaël Rouquier (1998). Verification uses Lean 4, Mathlib, and the Nanoda independent kernel checker.
