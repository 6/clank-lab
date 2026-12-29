import SurveyBridge
import Consequences

open Set KLPS

/- Entry file exposing the main theorems and the geometric shape-definition bridge
   for the paper, with axiom guards. -/

example {q r : ℕ} (hq : 0 < q) (hr : q + 1 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Shape q f → ∀ n : ℕ, r < n →
      con q n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  KLPS.problem7 hq hr

/-- info: 'KLPS.problem7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem7

example (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Shape q f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, q ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * con q n f / free r n f :=
  KLPS.problem9_ratio q hq

/-- info: 'KLPS.problem9_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem9_ratio

example (q : ℕ) :
    ∃ f : Fn, Smooth f ∧ Shape q f ∧ ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧
      ∀ k : ℕ, ∃ n : ℕ, k + q < n ∧ ∀ r ∈ Finset.Icc 1 k,
        (n : ℝ)^q * free r n f < B r * ((n : ℝ)^r * con q n f) :=
  KLPS.simultaneous q

/-- info: 'KLPS.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.simultaneous

example {f : Fn} (hf : ContDiffOn ℝ 1 f I) : MonotoneOn f I ↔ Shape 1 f :=
  KLPS.monotoneOn_iff_shape1 hf

/-- info: 'KLPS.monotoneOn_iff_shape1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.monotoneOn_iff_shape1

example {f : Fn} (hf : ContDiffOn ℝ 2 f I) : ConvexOn ℝ I f ↔ Shape 2 f :=
  KLPS.convexOn_iff_shape2 hf

/-- info: 'KLPS.convexOn_iff_shape2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.convexOn_iff_shape2

example {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) ↔ Shape 3 f :=
  KLPS.convexOn_deriv_iff_shape3 hf

/-- info: 'KLPS.convexOn_deriv_iff_shape3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.convexOn_deriv_iff_shape3

example {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    ConvexOn ℝ I (derivWithin f I) ↔ Shape 3 f :=
  KLPS.convexOn_derivWithin_Icc_iff_shape3 hf

/-- info: 'KLPS.convexOn_derivWithin_Icc_iff_shape3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.convexOn_derivWithin_Icc_iff_shape3

example {f : Fn} (hf : ContDiffOn ℝ 1 f I) : Delta1 f ↔ Shape 1 f :=
  KLPS.delta1_iff_shape hf

/-- info: 'KLPS.delta1_iff_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.delta1_iff_shape

example {f : Fn} (hf : ContDiffOn ℝ 2 f I) : Delta2 f ↔ Shape 2 f :=
  KLPS.delta2_iff_shape hf

/-- info: 'KLPS.delta2_iff_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.delta2_iff_shape

example {f : Fn} (hf : ContDiffOn ℝ 3 f I) : Delta3 f ↔ Shape 3 f :=
  KLPS.delta3_iff_shape hf

/-- info: 'KLPS.delta3_iff_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.delta3_iff_shape

example {q : ℕ} (hq : 0 < q) {f : Fn} (hf : ContDiffOn ℝ q f I) :
    Delta q f ↔ Shape q f :=
  KLPS.delta_iff_shape hq hf

/-- info: 'KLPS.delta_iff_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.delta_iff_shape

example {q : ℕ} (hq : 0 < q) (p : Poly) :
    Delta q (val p) ↔ Shape q (val p) :=
  KLPS.poly_delta_iff_shape hq p

/-- info: 'KLPS.poly_delta_iff_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.poly_delta_iff_shape

example {q : ℕ} (hq : 0 < q) (n : ℕ) (f : Fn) : conDelta q n f = con q n f :=
  KLPS.conDelta_eq_con hq n f

/-- info: 'KLPS.conDelta_eq_con' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.conDelta_eq_con

example (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Delta q f ∧ ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧
      ∀ k : ℕ, ∃ n : ℕ, k + q < n ∧ ∀ r ∈ Finset.Icc 1 k,
        (n : ℝ)^q * free r n f < B r * ((n : ℝ)^r * conDelta q n f) :=
  KLPS.simultaneous_survey q hq

/-- info: 'KLPS.simultaneous_survey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.simultaneous_survey

example (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Delta q f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, q ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta q n f / free r n f :=
  KLPS.problem9_ratio_survey q hq

/-- info: 'KLPS.problem9_ratio_survey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem9_ratio_survey

example {q r : ℕ} (hq : 0 < q) (hr : q + 1 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta q f → ∀ n : ℕ, r < n →
      conDelta q n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  KLPS.problem7_survey hq hr

/-- info: 'KLPS.problem7_survey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem7_survey

example :
    ∃ f : Fn, Smooth f ∧ Delta1 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 1 n f / free r n f :=
  KLPS.problem9_monotone

/-- info: 'KLPS.problem9_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem9_monotone

example :
    ∃ f : Fn, Smooth f ∧ Delta2 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 2 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 2 n f / free r n f :=
  KLPS.problem9_convex

/-- info: 'KLPS.problem9_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem9_convex

example :
    ∃ f : Fn, Smooth f ∧ Delta3 f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∀ r : ℕ, 3 ≤ r → ∀ (c : ℝ) (N : ℕ),
        ∃ n : ℕ, max r N < n ∧ c < (n : ℝ)^r * conDelta 3 n f / free r n f :=
  KLPS.problem9_convex_deriv

/-- info: 'KLPS.problem9_convex_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem9_convex_deriv

example {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta1 f → ∀ n : ℕ, r < n →
      conDelta 1 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  KLPS.problem7_monotone hr

/-- info: 'KLPS.problem7_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem7_monotone

example {r : ℕ} (hr : 3 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta2 f → ∀ n : ℕ, r < n →
      conDelta 2 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  KLPS.problem7_convex hr

/-- info: 'KLPS.problem7_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem7_convex

example {r : ℕ} (hr : 4 ≤ r) :
    ¬ ∃ c : ℝ, ∀ f : Fn, ContDiffOn ℝ r f I → Delta3 f → ∀ n : ℕ, r < n →
      conDelta 3 n f ≤ c * ((n : ℝ)^r)⁻¹ * free r n f :=
  KLPS.problem7_convex_deriv hr

/-- info: 'KLPS.problem7_convex_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem7_convex_deriv

example {f : Fn} (hf : ContDiffOn ℝ 1 f I) :
    Shape 1 f ↔ MonotoneOn f I :=
  KLPS.shape_one_iff hf

/-- info: 'KLPS.shape_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.shape_one_iff

example {f : Fn} (hf : ContDiffOn ℝ 2 f I) :
    Shape 2 f ↔ ConvexOn ℝ I f :=
  KLPS.shape_two_iff hf

/-- info: 'KLPS.shape_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.shape_two_iff

example {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    Shape 3 f ↔ ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) :=
  KLPS.shape_three_iff hf

/-- info: 'KLPS.shape_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.shape_three_iff

/- Upper comparison and printed Problems 6 and 8. The first three
   declarations take the two KLPS estimates as hypotheses. -/

/-- info: 'KLPS.sharp_ratio_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.sharp_ratio_upper

/-- info: 'KLPS.problem6_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem6_negative

/-- info: 'KLPS.problem8_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem8_negative

/-- info: 'KLPS.polynomial_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.polynomial_denominator

/-- info: 'KLPS.problem8_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KLPS.problem8_positive
