import Commuting
import Shifts

/-! The general definitions of the averaging and decomposition files agree
with those of Model.lean, and their hypotheses hold for the ordered fields. -/
namespace NJL.Model
open Averages Choquet

theorem states_match : States = stateSet CAR := rfl

theorem pure_match (φ : CAR →L[ℂ] ℂ) : IsPure φ ↔ φ ∈ Set.extremePoints ℝ (stateSet CAR) := Iff.rfl

theorem mean_match (F : Site → CAR) (n : ℕ) : mean F n = fieldMean F n := by
  have c : ((cube n).card : ℂ) = (((2 * (n:ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    rw [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, ← Complex.ofReal_natCast, Ergodic.times_card, Complex.ofReal_pow]
  rw [mean, c, ← Complex.ofReal_inv, Complex.coe_smul]
  rfl

/-- On-site bilinears move with the shifts. -/
theorem shift_bilinear {T : Site → CAR ≃⋆ₐ[ℂ] CAR}
    (h : ∀ k x d f, T k (field ⟨x, d, f⟩) = field ⟨k + x, d, f⟩) (D : Dirac) (U : Flavour)
    (k x : Site) : T k (bilinear D U x x) = bilinear D U (k + x) (k + x) := by
  rw [map_bilinear (T k) (a := 1) (b := 1) (x' := k + x) (y' := k + x)
    (fun d f => by rw [h, Complex.ofReal_one, one_smul])
    (fun d f => by rw [h, Complex.ofReal_one, one_smul]), mul_one, Complex.ofReal_one, one_smul]

/-- On-site bilinears at any two sites commute. -/
theorem site_commute (D : Dirac) (U : Flavour) (x y : Site) :
    bilinear D U x x * bilinear D U y y = bilinear D U y y * bilinear D U x x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · have hm : ∀ m ∈ {m : Mode | m.x ∈ ({y} : Set Site)}, m.x ≠ x := fun m hm e => h (e.symm.trans hm)
    exact bilinear_commute hm hm (bilinear_mem _ _ rfl rfl)

#print axioms states_match
#print axioms pure_match
#print axioms mean_match
#print axioms shift_bilinear
#print axioms site_commute
end NJL.Model
