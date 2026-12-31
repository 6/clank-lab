import Reduction
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Reversal exchanges the two open regions bounded by the unit circle.
The multiset argument retains repeated factors. -/

namespace HJ.ReverseCount
open Polynomial

private theorem coeff_pol (n : ℕ) (a : Word) (i : ℕ) :
    (pol n a).coeff i = if i ≤ n then (a i : ℂ) else 0 := by
  simp [pol]

private theorem degree_pol (n : ℕ) (a : Word) (he : a n = 1) :
    (pol n a).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_pol, hi.not_ge]
  · simp [coeff_pol, he]

private theorem pol_rev (n : ℕ) (a : Word) (he : a n = 1) :
    pol n (rev n a) = (pol n a).reverse := by
  ext i
  rw [coeff_reverse, degree_pol n a he]
  by_cases hi : i ≤ n
  · simp [coeff_pol, revAt_le hi, rev, hi]
  · simp [coeff_pol, revAt_eq_self_of_lt (lt_of_not_ge hi), hi]

private theorem reverse_one : (1 : ℂ[X]).reverse = 1 := by
  simpa using reverse_C (1 : ℂ)

private theorem reverse_linear (z : ℂ) (hz : z ≠ 0) :
    (X - C z).reverse = C (-z) * (X - C z⁻¹) := by
  have hx : (X : ℂ[X]).reverse = 1 := by
    simpa [reverse_one] using reverse_X_mul (1 : ℂ[X])
  rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hx, natDegree_X, pow_one,
    mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hz, map_neg, map_neg, map_one, sub_neg_eq_add, add_comm]

private theorem reverse_prod_roots (s : Multiset ℂ) (hs : 0 ∉ s) :
    ((s.map fun z => X - C z).prod.reverse).roots = s.map (fun z => z⁻¹) := by
  induction s using Multiset.induction_on with
  | empty => simp [reverse_one]
  | cons z s ih =>
    have hz : z ≠ 0 := fun h => hs (by simp [h])
    have ht : 0 ∉ s := fun h => hs (by simp [h])
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain,
      roots_mul (mul_ne_zero (mt reverse_eq_zero.mp (X_sub_C_ne_zero z))
        (mt reverse_eq_zero.mp (monic_multisetProd_X_sub_C s).ne_zero)),
      reverse_linear z hz, roots_C_mul _ (neg_ne_zero.mpr hz), roots_X_sub_C,
      ih ht, Multiset.singleton_add, Multiset.map_cons]

private theorem monic_pol (n : ℕ) (a : Word) (he : a n = 1) : (pol n a).Monic := by
  simp [Monic.def, leadingCoeff, degree_pol n a he, coeff_pol, he]

private theorem zero_not_root (n : ℕ) (a : Word) (ha : a 0 = 1) :
    0 ∉ (pol n a).roots := by
  intro h
  have hz : (pol n a).eval 0 = 0 := isRoot_of_mem_roots h
  simp [← coeff_zero_eq_eval_zero, coeff_pol, ha] at hz

/-- Inversion on the full root multiset of a Newman polynomial. -/
theorem roots_rev (n : ℕ) (a : Word) (ha : a 0 = 1) (he : a n = 1) :
    (pol n (rev n a)).roots = (pol n a).roots.map (fun z => z⁻¹) := by
  rw [pol_rev n a he, ← reverse_prod_roots _ (zero_not_root n a ha),
    ← (IsAlgClosed.splits (pol n a)).eq_prod_roots_of_monic (monic_pol n a he)]

/-- When there are no unit roots, the interior counts for the two words sum to n. -/
theorem card_add_card_rev (n : ℕ) (a : Word) (ha : a 0 = 1) (he : a n = 1)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → (pol n a).eval z ≠ 0) :
    ((pol n a).roots.filter fun z => ‖z‖ < 1).card +
      ((pol n (rev n a)).roots.filter fun z => ‖z‖ < 1).card = n := by
  have outside : ((pol n a).roots.filter fun z => ‖z⁻¹‖ < 1) =
      ((pol n a).roots.filter fun z => ¬ ‖z‖ < 1) := by
    apply Multiset.filter_congr
    intro z hz
    have hn : z ≠ 0 := fun h => zero_not_root n a ha (h ▸ hz)
    have hne : ‖z‖ ≠ 1 := fun h => hu z h (isRoot_of_mem_roots hz)
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hn), not_lt, le_iff_lt_or_eq]
    exact (or_iff_left hne.symm).symm
  rw [roots_rev n a ha he, Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def]
  rw [outside, ← Multiset.card_add, Multiset.filter_add_not,
    ← (IsAlgClosed.splits (pol n a)).natDegree_eq_card_roots, degree_pol n a he]

theorem exclude_both (h : Claim) :
    ∀ (n : ℕ) (a : Word), 21 ≤ n → bad n → binary (n+1) a → a n = 1 →
      (∀ z : ℂ, ‖z‖ = 1 → (pol n a).eval z ≠ 0) →
      let N := ((pol n a).roots.filter fun z => ‖z‖ < 1).card
      N ≠ 2 ∧ N ≠ n-2 := by
  intro n a hn hb ha he hu N
  refine ⟨fun hN => h n a hn hb ha he ⟨hu, hN⟩, ?_⟩
  intro hN
  have hr : binary (n+1) (rev n a) :=
    ⟨by simpa [rev] using he, fun i _ => ha.2 (n-i) (by omega)⟩
  have hend : rev n a n = 1 := by simpa [rev] using ha.1
  apply h n (rev n a) hn hb hr hend
  constructor
  · intro z hz hz0
    have hm := (mem_roots (monic_pol n (rev n a) hend).ne_zero).mpr hz0
    rw [roots_rev n a ha.1 he, Multiset.mem_map] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    rw [norm_inv, inv_eq_one] at hz
    exact hu w hz (isRoot_of_mem_roots hw)
  · have hc := card_add_card_rev n a ha.1 he hu
    unfold N at hN
    omega

#print axioms exclude_both
end HJ.ReverseCount
