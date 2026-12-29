# Checking the comparison

With elan installed, run `lake exe cache get` and `lake build` here. The
toolchain is Lean 4.34.0. The manifest pins Mathlib at
`5ed2965256430c3649e86755f9576b54eca72435`. The build of
[Challenge.lean](Challenge.lean) checks the six paper statements and the
geometric versions. It guards their axiom lists against any change from `propext`, `Classical.choice`
and `Quot.sound`.

* [Reduction](Reduction.lean) defines the errors, the simultaneous
  comparison and the Baire argument. [SurveyShape](SurveyShape.lean)
  defines the geometric classes of KLPS Section 4, identifies the two
  constrained errors in `conDelta_eq_con` and proves `simultaneous_survey`,
  `problem9_ratio_survey` and `problem7_survey`, with separate answers
  for the first three orders. [SurveyBridge](SurveyBridge.lean)
  states the equivalences in the direction of Lemmas 4–6. Values of a
  function outside the interval are irrelevant.
* [JetCone](JetCone.lean) builds the complete space. [LocalStage](LocalStage.lean)
  gives the lower bound via [LocalMoment](LocalMoment.lean) and
  [WindowTail](WindowTail.lean).
* [Frequency](Frequency.lean) sets the parameters for the polynomial
  in [BandCopy](BandCopy.lean). [SeedPolynomial](SeedPolynomial.lean)
  supplies the positive part. [Perturbation](Perturbation.lean) removes
  both terms near zero and [ScaledJets](ScaledJets.lean) controls the
  resulting error for each derivative order.
* [Density](Density.lean) proves the simultaneous bound.
  [Ratios](Ratios.lean) proves positivity of the denominators and
  answers both questions.
* [Consequences](Consequences.lean) proves the upper comparison in
  `sharp_ratio_upper`, then treats the printed questions in
  `problem6_negative`, `problem8_negative` and `problem8_positive`.
  The first three take two published estimates as explicit hypotheses.
  `EstimateNine` is KLPS (9) with the constant from its proof.
  `ClassicalEstimate` is the unconstrained bound in KLPS Section 10.
  The positive case and `polynomial_denominator` need neither input.
  [Challenge.lean](Challenge.lean) guards all five declarations.
