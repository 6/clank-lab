import LocalChoice
import FiniteWalsh
import CasselsTateRank

/-! Three finite statements used in the discriminant proof. The arithmetic
identifications and estimates supplying their hypotheses are in the paper. -/

namespace Challenge

open QuadraticDescent in
theorem localChoice (Z : Local → Prop)
    (closed : ∀ v w, Z v → Z w → Z (add v w))
    (singular : ∀ v, Z v → quadratic v = false)
    (transverse : ∀ v, Z v → unramified v → v = zero) :
    ∃ b : Bool, ∀ v, Z v → ramified b v → v = zero :=
  avoidingPlane Z closed singular transverse

open FiniteWalsh in
theorem patternCount {k : ℕ} {α : Type*} (A : Finset α)
    (bit : Fin k → α → Bool) (p : Fin k → Bool) (Δ : ℝ)
    (bounds : ∀ S ≠ ∅, |signedSum A bit S| ≤ Δ) :
    |(2 : ℝ) ^ k * matchCount A bit p - A.card| ≤ ((2 : ℝ) ^ k - 1) * Δ :=
  scaled_discrepancy A bit p Δ bounds

open Module in
open scoped Quotient in
theorem fixedSpaceLoss {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)
    (alt : B.IsAlt) (W : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (LinearMap.range B) ≤
      finrank (ZMod 2) (LinearMap.range (B.restrict W)) + 2 * finrank (ZMod 2) (V ⧸ W) :=
  CasselsTateRank.alternating_rank_restriction B alt W

end Challenge

/-- info: 'Challenge.localChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.localChoice

/-- info: 'QuadraticDescent.samePreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuadraticDescent.samePreimage

/-- info: 'QuadraticDescent.preserveSites' does not depend on any axioms -/
#guard_msgs in
#print axioms QuadraticDescent.preserveSites

/-- info: 'Challenge.patternCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.patternCount

/-- info: 'FiniteWalsh.signedSum_moebius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteWalsh.signedSum_moebius

/-- info: 'FiniteWalsh.eventual_interval_patterns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteWalsh.eventual_interval_patterns

/-- info: 'Challenge.fixedSpaceLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.fixedSpaceLoss

/-- info: 'CasselsTateRank.alternating_orthogonal_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CasselsTateRank.alternating_orthogonal_complement

/-- info: 'CasselsTateRank.codim_only_bound_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CasselsTateRank.codim_only_bound_false
