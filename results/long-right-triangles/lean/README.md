# What Lean checks

Run `lake exe cache get` and `lake build` here with elan. The project pins Lean and Mathlib. The [paper](../paper/paper.pdf) gives the written proof. [Challenge.lean](Challenge.lean) checks the axiom lists, including those of the results below.

## Theorem 1 and Lemma 2

[Paper.lean](Paper.lean) combines [the measurable case](MeasurableObstruction.lean) (`Graham.MeasurableObstruction.inputs_measurable`) and [transfer](Finite/Transfer/RealTransfer.lean) (`Graham.Transfer.RealTransfer.transfer_real`) in `Graham.Paper.realInputs`. The applications of Lemmas 6 and 7 to these inputs are `Graham.Paper.realClaim` and `Graham.Paper.euclideanConclusion`. Applying `Graham.placements` gives `Graham.Paper.monochromatic` with the sign explicit. The one cited hypothesis is [`Graham.ArcOverlap.ChristIliopoulouThm1_5`](ArcOverlap.lean), a specialization of Christ–Iliopoulou, Amer. J. Math. 144 (2022), Theorem 1.5. [ArcEndpoints.lean](ArcEndpoints.lean) proves that replacing the closed arcs in the published bound by open arcs leaves the integral unchanged.

[MeasureBridge.lean](MeasureBridge.lean) relates rectangle generation and cube covers to Borel measurability and angular nullity. In `Graham.Paper.measurable` a Lebesgue measurable coloring agrees almost everywhere with a Borel representative. Translation invariance gives agreement at all three vertices for almost every placement. The direction angle ranges over (−π, π) with density 1/(2π), omitting one null direction. The same hypothesis is used for [Lemma 4](TorusSmoothing.lean). Appendices A and B of the paper only outline these two proofs.

Statement (B) in Section 3 is transfer from the full plane to a Borel coloring with null plus placements. Lemma 3 in the paper starts with the countable plane and concludes nullity for each sign, and Lemma 5 covers every countable real closed field. Those two full statements have written proofs only. So do three remarks in Section 1, that every congruent copy has the form in Theorem 1, that Lemma 2 holds for the other orientation, and that finite witnesses exist in the countable field.

## Conditional deductions

- [Graham.lean](Graham.lean) — Lemma 6. Squared distances for both signs and the deduction from the two inputs over a linearly ordered commutative ring. `Graham.distances` · `Graham.main_of_inputs`

- [RealPlane.lean](RealPlane.lean) — Lemma 7. With the same inputs over the reals, one threshold works for every larger height. This includes ordinary distances in the complex plane and in EuclideanSpace ℝ (Fin 2), and a signed placement version. `Graham.real_reduction` · `Graham.square_distance` · `Graham.euclidean` · `Graham.placements` · `Graham.euclideanSpace`

## Clipping, the spindle and three stages

- [Ramp.lean](Ramp.lean) — Lemma 8. The clipping inequalities use outputs scaled by twice the width parameter. `TriangleRamp.keep` · `TriangleRamp.one` · `TriangleRamp.two` · `TriangleRamp.slack` · `TriangleRamp.gap`

- [Spindle.lean](Spindle.lean) — Lemma 9. Seven distinct sites, eleven unit edges, a monochromatic edge in every three-coloring, propagation and both weight bounds with the equality case at 3/5. `Graham.Spindle.unit` · `Graham.Spindle.distinct` · `Graham.Spindle.forced` · `Graham.Spindle.fullness` · `Graham.Spindle.weighted`

- [Path.lean](Path.lean) — The bound when the total exceeds two, and Lemma 10 given the three stages and the initial bound. Appendix B.3 constructs the trials and explains how conditional means give the balance conditions stated in Appendix F. `TriangleSpindle.spindle` · `TriangleSpindle.noPath`

## The countable plane and spectral argument

- [Height.lean](Height.lean) — The algebraic plane at real height H, its coordinates and closure properties, including roots of units. `Graham.Height.countable_plane` · `Graham.Height.height` · `Graham.Height.closed` · `Graham.Height.coordinates` · `Graham.Height.unit_root`

- [Density.lean](Density.lean) — Approximation by translations and rotations. `Graham.Germs.dense_plane` · `Graham.Germs.dense_units`

- [Cover.lean](Cover.lean) — Trivial finite action given all roots, and a finite cover under convergence on translates. `Graham.finite_action` · `Graham.finite_cover`

- [Histogram.lean](Histogram.lean) — Bin and list estimates and the collision bound assuming integrability and retained mass. `Graham.Histogram.centres` · `Graham.Histogram.top` · `Graham.Histogram.retain` · `Graham.Histogram.collision`

- [Radial.lean](Radial.lean) — Chords and modulus identities. `Graham.two_units` · `Graham.radial` · `Graham.doubled_real`

- [Grid.lean](Grid.lean) — Lemma 11 for commuting integer actions, interval sections and the prescribed tests. `TriangleGrid.Grid.cover`

- [Axes.lean](Axes.lean) — Application of the grid cover to axes. `Graham.Axes.cover`

- [Interp.lean](Interp.lean) — Interpolation tests for units. `Interp.tests`

- [Rational.lean](Rational.lean) — Finite tests for rational spanning. `Graham.Axes.finite_tests`

- [SpanTests.lean](SpanTests.lean) — Lemma 12. One finite set works for all assignments from a nonempty finite family, in every subfield of ℂ containing i. For the algebraic closure of ℚ(x) with x real this is the template property proved earlier by Plasma AI ([erdos-173](https://github.com/plasma-ai/erdos-173)). The proof here is different and uses interpolation and an ultrafilter argument for selection. `Graham.Axes.axis_nonempty` · `Graham.Axes.spanning`

- [Words.lean](Words.lean) — Common denominator and length bound for both targets. `Graham.Axes.bounded_words`

- [Residues.lean](Residues.lean) — Projection bound and cost of signed steps. `Graham.Axes.uniform_projection` · `Graham.Axes.signed_cost`

- [Interval.lean](Interval.lean) — Interval bound assuming the cover and difference inequalities. `Graham.Axes.forcing_interval`

## Parity and finite constraints

- [Sites.lean](Sites.lean) — Diagonal error and distinct grid sites. `Graham.diagonal_mass` · `Graham.distinct_sites`

- [Triples.lean](Triples.lean) — Half-marginal table without the all-one event and the four exclusions from both signs. `Graham.parity_table` · `Graham.corners`

- [Separation.lean](Separation.lean) — A separating bit assignment under the finite probability constraints. `Graham.separate`

- [Parity.lean](Parity.lean) — Lemma 13 under the rotation and chord identities for both maps. `TriangleParity.rigidity` · `TriangleParity.fourth`

- [Germs.lean](Germs.lean) — Sequence germs modulo eventual equality. `Graham.Germs.diagonal` · `Graham.Germs.third` · `Graham.Germs.infinite_order`

- [Geometry.lean](Geometry.lean) — Generation by tangent chords. `Graham.Germs.generate`

- [Double.lean](Double.lean) — Equivariant doubling and nonseparation. `Graham.Germs.double` · `Graham.Germs.obstruction`

- [Chord.lean](Chord.lean) — Character argument in characteristic two and the period contradicting separation. `Chord.character` · `Chord.period` · `Chord.contradiction`

- [Patches.lean](Patches.lean) — Finite constraints forcing agreement at nearby distinct sites. For (B), [Finite/Transfer/Parity.lean](Finite/Transfer/Parity.lean) uses these constraints and continuity in probability to exclude three half marginals for both signs (equation 5). `Graham.Germs.patches`

- [Local.lean](Local.lean) — Selection and compactness. Lemma 17 extracts a finite set assuming forcing. It supplies no explicit witness. `Graham.pool` · `Graham.compact_labels` · `Graham.finite_forcing`

## Rectangle constraints and rounding

- [Rectangle.lean](Rectangle.lean) — Pointwise color and weight identities, including the exceptional weights in Lemma 14. `TriangleRectangle.rectangle` · `TriangleRectangle.three` · `TriangleRectangle.twoFull` · `TriangleRectangle.uniform` · `TriangleRectangle.fair`

- [Ladder.lean](Ladder.lean) — The eight-site count in Lemma 15 and a contradiction given the pair expectations and row constraints. `TriangleLadder.grid` · `TriangleLadder.count` · `TriangleLadder.impossible`

- [RoundBase.lean](RoundBase.lean) — Repeated colors and uniformity with three full corners under a common law with pair independence. `TriangleRound.Law.Rect.sum` · `TriangleRound.Law.Rect.repeatAE` · `TriangleRound.Law.Rect.threeFull`

- [RoundTwo.lean](RoundTwo.lean) — Two full corners and propagation of uniformity. `TriangleRound.Law.Rect.twoFull` · `TriangleRound.Law.Rect.edgeUniform` · `TriangleRound.Law.Rect.propagate`

- [RoundLadder.lean](RoundLadder.lean) — The ladder contradiction for adjacent full sites. `TriangleRound.Law.Rect.allUniform` · `TriangleRound.Law.noAdjacent`

- [RoundFair.lean](RoundFair.lean) — Palette and quarter bounds. `TriangleRound.Law.Rect.samePalette` · `TriangleRound.Law.Rect.allQuarters`

- [RoundRule.lean](RoundRule.lean) — The ordered rule, including ties, under the rectangle hypotheses. `TriangleRound.Law.firstHeavy` · `TriangleRound.Law.firstMinimum` · `TriangleRound.Law.middle` · `TriangleRound.Law.Rect.round`

- [RoundGrid.lean](RoundGrid.lean) — Excluding adjacent full sites in both directions and rounding on the grid. `TriangleRound.Law.OnGrid.horizontal` · `TriangleRound.Law.OnGrid.vertical` · `TriangleRound.Law.OnGrid.round`

- [Rounding.lean](Rounding.lean) — Borel choice and the rectangle rule. `Graham.measurable_choice` · `Graham.rectangle_rule`

- [Law.lean](Law.lean) — Lemma 16 for one fixed law with measurable labels, pair independence, pointwise avoidance for both signs and exclusion of three half marginals for the same color. `Graham.fixed_law` · `Graham.round_probability`
