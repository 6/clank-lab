# What Lean checks

From this folder, run `cd finite`, `lake exe cache get` and `lake build graham/Graham Finite` with elan. The first target includes [Parity.lean](Parity.lean) for Lemma 13. Then run `cd ../check` and `lake build` for the [specialization of Lemma 4](check/Challenge.lean). The project pins Lean and Mathlib. The [paper](../paper/paper.pdf) gives the written proof. [Full.lean](finite/Full.lean) checks that each of eight results uses just `propext`, `Classical.choice` and `Quot.sound`.

## Theorem 1 and Lemma 2

[Full.lean](finite/Full.lean) combines `Graham.Full.inputs_measurable` and [`Graham.Transfer.RealTransfer.transfer_real`](finite/Finite/Transfer/RealTransfer.lean) in `Graham.Full.realInputs`. Lemmas 6 and 7 then give `Graham.Full.realClaim` and `Graham.Full.euclideanConclusion`. Applying `Graham.placements` gives `Graham.Full.monochromatic` with the sign explicit.

The [measurable proof](finite/MeasurableObstruction.lean) uses a case of Christ and Iliopoulou, Amer. J. Math. 144 (2022), Theorem 1.5. [`Graham.Pollard.arc_bound`](finite/ArcBound.lean) proves [`Graham.ArcOverlap.ChristIliopoulouThm1_5`](finite/ArcOverlap.lean) for three Borel functions with values in [0, 1] on a second-countable compact connected Hausdorff abelian group with Haar probability measure. It follows from [`Graham.Pollard.truncated_convolution`](finite/Pollard.lean), a version for functions of [Tao's Theorem 1.1](https://arxiv.org/abs/1711.04337). Christ and Iliopoulou deduce their inequality for sets from Tao's in Sections 2 and 3. In the main case `arc_bound` truncates at the level they use, but works directly with functions. The proof of the truncated bound adapts Tao's proof in Section 2, which uses an argument of [Ruzsa](https://doi.org/10.4064/fm-140-3-247-254), with pointwise minima and maxima for intersections and unions. [Pollard's original inequality](https://doi.org/10.1112/jlms/s2-8.3.460) concerns cyclic groups of prime order. The endpoints of the arcs have measure zero.

[MeasureBridge.lean](finite/MeasureBridge.lean) relates rectangle generation and cube covers to Borel measurability and angular nullity. In `Graham.Full.measurable` a Lebesgue measurable coloring agrees almost everywhere with a Borel representative. Translation invariance gives agreement at all three vertices for almost every placement. The direction angle ranges over (−π, π) with density 1/(2π), omitting one null direction. For [Lemma 4](finite/TorusSmoothing.lean), apply `Graham.TorusSmoothing.eq1_torus_smoothing` to `Graham.Pollard.arc_bound`. Appendices A and B of the paper only outline these two proofs.

Statement (B) in Section 3 is transfer from the full plane to a Borel coloring with null plus placements. Lemma 3 in the paper starts with the countable plane and concludes nullity for each sign, and Lemma 5 covers every countable real closed subfield of ℝ. Those two full statements have written proofs only. So do three remarks in Section 1, that every congruent copy has the form in Theorem 1, that Lemma 2 holds for the other orientation, and that finite witnesses exist in the countable field.

## Conditional deductions

- [Graham.lean](Graham.lean) — Lemma 6. Squared distances for both signs and the deduction from the two inputs over a linearly ordered commutative ring. `Graham.distances` · `Graham.main_of_inputs`

- [RealPlane.lean](finite/RealPlane.lean) — Lemma 7. With the same inputs over the reals, one threshold works for every larger height. This includes ordinary distances in the complex plane and in EuclideanSpace ℝ (Fin 2), and a signed placement version. `Graham.real_reduction` · `Graham.square_distance` · `Graham.euclidean` · `Graham.placements` · `Graham.euclideanSpace`

## Clipping, the spindle and three stages

- [Ramp.lean](Ramp.lean) — Lemma 8. The clipping inequalities use outputs scaled by twice the width parameter. `TriangleRamp.keep` · `TriangleRamp.one` · `TriangleRamp.two` · `TriangleRamp.slack` · `TriangleRamp.gap`

- [Spindle.lean](finite/Spindle.lean) — Lemma 9. Seven distinct sites, eleven unit edges, a monochromatic edge in every three-coloring, propagation and both weight bounds with the equality case at 3/5. `Graham.Spindle.unit` · `Graham.Spindle.distinct` · `Graham.Spindle.forced` · `Graham.Spindle.fullness` · `Graham.Spindle.weighted`

- [Path.lean](Path.lean) — The bound when the total exceeds two, and Lemma 10 given the three stages and the initial bound. Appendix B.3 constructs the trials and explains how conditional means give the balance conditions stated in Appendix F. `TriangleSpindle.spindle` · `TriangleSpindle.noPath`

## The countable plane and spectral argument

- [Height.lean](finite/Height.lean) — The algebraic plane at real height H, its coordinates and closure properties, including roots of units. `Graham.Height.countable_plane` · `Graham.Height.height` · `Graham.Height.closed` · `Graham.Height.coordinates` · `Graham.Height.unit_root`

- [Density.lean](finite/Density.lean) — Approximation by translations and rotations. `Graham.Germs.dense_plane` · `Graham.Germs.dense_units`

- [Cover.lean](finite/Cover.lean) — Trivial finite action given all roots, and a finite cover under convergence on translates. `Graham.finite_action` · `Graham.finite_cover`

- [Histogram.lean](finite/Histogram.lean) — Bin and list estimates and the collision bound assuming integrability and retained mass. `Graham.Histogram.centres` · `Graham.Histogram.top` · `Graham.Histogram.retain` · `Graham.Histogram.collision`

- [Radial.lean](finite/Radial.lean) — Chords and modulus identities. `Graham.two_units` · `Graham.radial` · `Graham.doubled_real`

- [Grid.lean](Grid.lean) — Lemma 11 for commuting integer actions, interval sections and the prescribed tests. `TriangleGrid.Grid.cover`

- [Axes.lean](finite/Axes.lean) — Application of the grid cover to axes. `Graham.Axes.cover`

- [Interp.lean](finite/Interp.lean) — Interpolation tests for units. `Interp.tests`

- [Rational.lean](finite/Rational.lean) — Finite tests for rational spanning. `Graham.Axes.finite_tests`

- [SpanTests.lean](finite/SpanTests.lean) — Lemma 12. One finite set works for all assignments from a nonempty finite family, in every subfield of ℂ containing i. For the algebraic closure of ℚ(x) with x real this is the template property proved earlier by Plasma AI ([erdos-173](https://github.com/plasma-ai/erdos-173)). The proof here is different and uses interpolation and an ultrafilter argument for selection. `Graham.Axes.axis_nonempty` · `Graham.Axes.spanning`

- [Words.lean](finite/Words.lean) — Common denominator and length bound for both targets. `Graham.Axes.bounded_words`

- [Residues.lean](finite/Residues.lean) — Projection bound and cost of signed steps. `Graham.Axes.uniform_projection` · `Graham.Axes.signed_cost`

- [Interval.lean](finite/Interval.lean) — Interval bound assuming the cover and difference inequalities. `Graham.Axes.forcing_interval`

## Parity and finite constraints

- [Sites.lean](finite/Sites.lean) — Diagonal error and distinct grid sites. `Graham.diagonal_mass` · `Graham.distinct_sites`

- [Triples.lean](finite/Triples.lean) — Half-marginal table without the all-one event and the four exclusions from both signs. `Graham.parity_table` · `Graham.corners`

- [Separation.lean](finite/Separation.lean) — A separating bit assignment under the finite probability constraints. `Graham.separate`

- [Parity.lean](Parity.lean) — Lemma 13 under the rotation and chord identities for both maps. `TriangleParity.rigidity` · `TriangleParity.fourth`

- [Germs.lean](finite/Germs.lean) — Sequence germs modulo eventual equality. `Graham.Germs.diagonal` · `Graham.Germs.third` · `Graham.Germs.infinite_order`

- [Geometry.lean](finite/Geometry.lean) — Generation by tangent chords. `Graham.Germs.generate`

- [Double.lean](finite/Double.lean) — Equivariant doubling and nonseparation. `Graham.Germs.double` · `Graham.Germs.obstruction`

- [Chord.lean](finite/Chord.lean) — Character argument in characteristic two and the period contradicting separation. `Chord.character` · `Chord.period` · `Chord.contradiction`

- [Patches.lean](finite/Patches.lean) — Finite constraints forcing agreement at nearby distinct sites. For (B), [Finite/Transfer/Parity.lean](finite/Finite/Transfer/Parity.lean) uses these constraints and continuity in probability to exclude three half marginals for both signs (equation 5). `Graham.Germs.patches`

- [Local.lean](finite/Local.lean) — Selection and compactness. Lemma 17 extracts a finite set assuming forcing. It supplies no explicit witness. `Graham.pool` · `Graham.compact_labels` · `Graham.finite_forcing`

## Rectangle constraints and rounding

- [Rectangle.lean](Rectangle.lean) — Pointwise color and weight identities, including the exceptional weights in Lemma 14. `TriangleRectangle.rectangle` · `TriangleRectangle.three` · `TriangleRectangle.twoFull` · `TriangleRectangle.uniform` · `TriangleRectangle.fair`

- [Ladder.lean](Ladder.lean) — The eight-site count in Lemma 15 and a contradiction given the pair expectations and row constraints. `TriangleLadder.grid` · `TriangleLadder.count` · `TriangleLadder.impossible`

- [RoundBase.lean](finite/RoundBase.lean) — Repeated colors and uniformity with three full corners under a common law with pair independence. `TriangleRound.Law.Rect.sum` · `TriangleRound.Law.Rect.repeatAE` · `TriangleRound.Law.Rect.threeFull`

- [RoundTwo.lean](finite/RoundTwo.lean) — Two full corners and propagation of uniformity. `TriangleRound.Law.Rect.twoFull` · `TriangleRound.Law.Rect.edgeUniform` · `TriangleRound.Law.Rect.propagate`

- [RoundLadder.lean](finite/RoundLadder.lean) — The ladder contradiction for adjacent full sites. `TriangleRound.Law.Rect.allUniform` · `TriangleRound.Law.noAdjacent`

- [RoundFair.lean](finite/RoundFair.lean) — Palette and quarter bounds. `TriangleRound.Law.Rect.samePalette` · `TriangleRound.Law.Rect.allQuarters`

- [RoundRule.lean](finite/RoundRule.lean) — The ordered rule, including ties, under the rectangle hypotheses. `TriangleRound.Law.firstHeavy` · `TriangleRound.Law.firstMinimum` · `TriangleRound.Law.middle` · `TriangleRound.Law.Rect.round`

- [RoundGrid.lean](finite/RoundGrid.lean) — Excluding adjacent full sites in both directions and rounding on the grid. `TriangleRound.Law.OnGrid.horizontal` · `TriangleRound.Law.OnGrid.vertical` · `TriangleRound.Law.OnGrid.round`

- [Rounding.lean](finite/Rounding.lean) — Borel choice and the rectangle rule. `Graham.measurable_choice` · `Graham.rectangle_rule`

- [Law.lean](finite/Law.lean) — Lemma 16 for one fixed law with measurable labels, pair independence, pointwise avoidance for both signs and exclusion of three half marginals for the same color. `Graham.fixed_law` · `Graham.round_probability`

## Independent replay

An OpenAI model completed the Lean proof and an Anthropic model independently checked the statement and replayed the proof of Theorem 1. The replay covers the eight results at the end of [Full.lean](finite/Full.lean), including both inputs. The separate [Lemma 4 check](check/Challenge.lean) uses the Lean kernel.

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `lake build` and [nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) with `cargo build --release --locked --bin nanoda_bin`. Put `.lake/build/bin/lean4export` and `target/release/nanoda_bin` from the two builds on your `PATH`. After the Lake build, run these commands from this folder on Linux with Python 3 and about 2 GB of free disk space for the exports.

```sh
cd finite
out=$(mktemp -d)
sh replay.sh export "$out"
sh replay.sh check "$out"
sh replay.sh reject "$out"
sh replay.sh lean-control "$out"
```

The [export audit](finite/audit-export.py) checks for all eight proofs and the three axioms, then makes a second copy in which one proof is replaced by its type. Nanoda checks the original. The final two commands succeed when nanoda and Lean each reject that error.
