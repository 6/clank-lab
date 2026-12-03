module

public import QuarticExtraction

/-!
# The genus-two Riemann hypothesis for Weng zeta

`FieldOrder` presents a prime power and uses Mathlib's canonical finite
field of that order. `Curve` is a smooth, proper, geometrically connected
scheme of relative dimension one over that field. The degree of its Artin
numerator is computed from Mathlib's polynomial degree and the extension
point counts.

The three prior inputs are the genus-two Hasse–Weil theorem for the Artin
numerator with the Jacobian order formula (`HasseWeilForGenusTwo`), the
point injections induced by the canonical degree-two map to the projective
line (Hartshorne, *Algebraic Geometry*, IV.5.2–5.3,
`CanonicalPencilForGenusTwo`), and the degree, reciprocity, pole value,
and constant-term positivity for Weng–Zagier's pole-cleared zeta
(doi:10.1073/pnas.1912501117, §7, `PublishedWengShape`).

The fourth parameter is the acceptance of the exact rational checker,
replayed with `lake env lean --run finite/Replay.lean --all`. Replay
evaluates the Boolean through Lean's executable runtime. The soundness
theorem in `FiniteArithmetic` proves the consequence of Boolean acceptance.
-/

@[expose] public noncomputable section

open WengGenusTwo WengGenusTwo.Geometry
open scoped BigOperators

namespace Challenge

/-- The logarithmic derivative determines the coefficients of the Artin numerator. -/
def HasGenusTwo {F : FieldOrder} (X : Curve F) : Prop :=
  ∃ P : Polynomial ℤ,
    (P.coeff 0 = 1 ∧ ∀ r : ℕ,
      (r + 1 : ℤ) * P.coeff (r + 1) =
        ∑ i ∈ Finset.range (r + 1), P.coeff i *
        ((extensionPointCount X (r - i) : ℤ) - (F.q : ℤ) ^ (r - i + 1) - 1)) ∧
    P.natDegree = 4

/-- Weng–Zagier's formula defines `wengZeta` in the rank variable `T`.
The Mathlib rational-function numerator is taken after clearing the two poles. -/
def PoleClearedNumerator {F : FieldOrder} (X : Curve F) (n : ℕ) : Polynomial ℚ :=
  ((1 - RatFunc.X) * (1 - RatFunc.C ((F.q : ℚ) ^ n) * RatFunc.X) * wengZeta X n).num

/-- For every prime power, every genus-two curve, and every positive rank, the
pole-cleared numerator has degree four and every complex zero has modulus
`q^(-n/2)`. -/
theorem genus_two_riemann_hypothesis
    (hasseWeil : HasseWeilForGenusTwo)
    (canonicalPencil : CanonicalPencilForGenusTwo)
    (wengZagier : PublishedWengShape)
    (finiteAccepted : FiniteArithmetic.checks = true)
    (F : FieldOrder) (X : Curve F) (hX : HasGenusTwo X) (n : ℕ) (hn : 0 < n) :
    (PoleClearedNumerator X n).natDegree = 4 ∧
      ∀ t : ℂ, (PoleClearedNumerator X n).eval₂ (algebraMap ℚ ℂ) t = 0 →
        ‖t‖ = (Real.sqrt ((F.q : ℝ) ^ n))⁻¹ :=
  genusTwoRH_of_published_inputs hasseWeil canonicalPencil wengZagier finiteAccepted F X hX n hn

end Challenge

/-- info: 'Challenge.genus_two_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.genus_two_riemann_hypothesis

/-- info: 'WengGenusTwo.FiniteArithmetic.finite_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WengGenusTwo.FiniteArithmetic.finite_arithmetic

/-- info: 'WengGenusTwo.MasterRecurrence.frozen_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WengGenusTwo.MasterRecurrence.frozen_controls
