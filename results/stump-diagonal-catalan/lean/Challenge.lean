import Disproof
import Reynolds
import G4Exact
import MainG4

/-!
# Headline theorems and axiom guards

This file gathers the four headline Lean theorems proved in this package
(corresponding to Lemma 2(a), Lemma 2(b), Proposition 3, and Theorem 1(a) of
the paper) and verifies with `#guard_msgs in #print axioms` that each rests
solely on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry` and no `native_decide`.
-/

namespace Challenge

open Stump
open Matrix
open MvPolynomial

/-- Lemma 2(a) (`lem:reynolds(i)`): for any finite matrix group `W ⊆ GL(ℓ, ℂ)`
acting diagonally on `Sym(V* ⊕ V)`, `M^(1)(W) = e_ε(S / I) ≅ D / B_+ D` as
bigraded `W`-modules. -/
theorem reynolds_m1 (ℓ : ℕ) (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hgroup : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W ∧
      (∀ g ∈ W, ∀ h ∈ W, g * h ∈ W) ∧
      (∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W)) :
    ∃ (G : Subgroup (GeneralLinearGroup (Fin ℓ) ℂ)) (_ : Fintype G),
      (∀ g : Matrix (Fin ℓ) (Fin ℓ) ℂ, g ∈ W ↔ ∃ u : G, (u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) = g) ∧
      ∃ Φ : M1 G ≃ₗ[ℂ] (detSubmod G ⧸ BplusD G),
        (∀ g : G, ∀ x : M1 G, Φ (actM1 G g x) = actQuotD G g (Φ x)) ∧
        (∀ a b : ℕ, ∀ x : M1 G, x ∈ M1Bideg G a b ↔ Φ x ∈ quotDBideg G a b) :=
  Stump.reynolds_m1 ℓ W hgroup

/-- Lemma 2(b) (`lem:reynolds(ii)`): for any finite matrix group `W ⊆ GL(ℓ, ℂ)`
with `det(g)^2 = 1` for all `g ∈ W` (in particular any finite real reflection
group), `M^(2)(W) = e_ε((A / A I) ⊗ ε) ≅ (D^2 / B_+ D^2) ⊗ ε` as bigraded
`W`-modules. -/
theorem reynolds_m2 (ℓ : ℕ) (W : Finset (Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hgroup : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ∈ W ∧
      (∀ g ∈ W, ∀ h ∈ W, g * h ∈ W) ∧
      (∀ g ∈ W, IsUnit g.det ∧ g⁻¹ ∈ W))
    (hreal : ∀ g ∈ W, g.det ^ 2 = 1) :
    ∃ (G : Subgroup (GeneralLinearGroup (Fin ℓ) ℂ)) (_ : Fintype G),
      (∀ g : Matrix (Fin ℓ) (Fin ℓ) ℂ, g ∈ W ↔ ∃ u : G, (u.1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) = g) ∧
      ∃ Ψ : M2 G ≃ₗ[ℂ] (D2Submod G ⧸ BplusD2 G),
        (∀ g : G, ∀ x : M2 G, Ψ (actM2 G g x) = actQuotD2Twisted G g (Ψ x)) ∧
        (∀ a b : ℕ, ∀ x : M2 G, x ∈ M2Bideg G a b ↔ Ψ x ∈ quotD2Bideg G a b) :=
  Stump.reynolds_m2 ℓ W hgroup hreal

/-- Proposition 3 (`prop:g4`): exact bidegree multiplicities of `M^(1)(G₄)` for
all `(a, b) ∈ ℕ²`. -/
theorem prop_g4 (a b : ℕ) :
    Module.finrank ℂ (g4ComponentBideg a b) =
      if (a, b) ∈ witnessBidegrees then 1 else 0 :=
  Stump.prop_g4 a b

/-- Theorem 1(a) (`thm:main(i)`): exact invariants (`|G₄| = 24`, degrees `4, 6`,
`h = 6`, `N = 8`, `N* = 4`, `Cat^(1) = 5`), exact dimension `6 ≠ 5`, exact
bigraded Hilbert series, both shifted `q`-specializations (and both swapped-shift
readings), and non-palindromy for `G₄ := ⟨S, T⟩` at `m = 1`. -/
theorem thm_main_g4 :
    WellGeneratedTwo (G4 zeta) ∧
    Nat.card (G4 zeta) = 24 ∧
    (∀ (v : Fin 2 → ℂ) (a b : ℂ), S zeta *ᵥ v = a • v → T zeta *ᵥ v = b • v → v = 0) ∧
    (S zeta) ^ 3 = 1 ∧ (T zeta) ^ 3 = 1 ∧ S zeta * T zeta ≠ T zeta * S zeta ∧
    HasDegrees zeta 4 6 ∧
    coxeterNumber 4 6 = 6 ∧
    reflectionCountFormula 4 6 = 8 ∧
    hyperplaneCountFormula 4 6 = 4 ∧
    Nat.card {g : G4 zeta // Reflection g.val} = 8 ∧
    (∃ H : Fin 4 → (Fin 2 → ℂ),
      (∀ i, H i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, H i ≠ c • H j) ∧
      (∀ g : G4 zeta, Reflection g.val → ∃ i, ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i) ∧
      (∀ i, ∃ g : G4 zeta, Reflection g.val ∧ ∀ v, g.val *ᵥ v = v ↔ ∃ c : ℂ, v = c • H i)) ∧
    catOne 4 6 = 5 ∧
    Module.finrank ℂ g4Component = 6 ∧
    (Module.finrank ℂ g4Component : ℚ) ≠ catOne 4 6 ∧
    (∀ a b : ℕ,
      g4HilbertSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        (Module.finrank ℂ (g4ComponentBideg a b) : ℤ)) ∧
    g4HilbertSeries =
      X 1 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 +
      X 0 ^ 3 * X 1 + X 0 ^ 5 * X 1 + X 0 ^ 8 ∧
    qInt 4 * qInt 6 * qCatG4 = qInt 10 * qInt 12 ∧
    g4Spec1 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 2) ∧
    g4Spec1 ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec2 = Polynomial.toLaurent (qCatG4 + Polynomial.X ^ 10) ∧
    g4Spec2 ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec1Swapped ≠ Polynomial.toLaurent qCatG4 ∧
    g4Spec2Swapped ≠ Polynomial.toLaurent qCatG4 ∧
    (qCatG4 + Polynomial.X ^ 2).reverse ≠ (qCatG4 + Polynomial.X ^ 2) ∧
    ¬ ∃ c : ℤ, ∀ k : ℤ, g4Spec1.coeff k = g4Spec1.coeff (c - k) :=
  Stump.thm_main_g4

/-- info: 'Challenge.reynolds_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reynolds_m1

/-- info: 'Challenge.reynolds_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reynolds_m2

/-- info: 'Challenge.prop_g4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_g4

/-- info: 'Challenge.thm_main_g4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thm_main_g4

/-- info: 'Stump.stump_conjecture_false_G4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stump.stump_conjecture_false_G4

end Challenge
