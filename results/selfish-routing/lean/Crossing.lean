import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Charging crossings on a finite grid

The forward estimate compares good atoms in a level interval with the
good atoms in its final window. The reverse estimate charges a pin to a
whole window on which the gain bound holds.
-/

namespace Traffic.V2
open Finset

private theorem window_gain {s : Finset ℕ} {d : ℕ} {w g : ℕ → ℝ} {b c : ℝ}
    (hs : s.card = d) (hc : 0 ≤ c)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, b ≤ w i)
    (hg : ∀ i ∈ s, c ≤ g i) :
    (d : ℝ) * (b * c) ≤ ∑ i ∈ s, w i * g i := by
  calc
    _ = ∑ _i ∈ s, b * c := by rw [sum_const, hs, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i hi =>
      mul_le_mul (hb i hi) (hg i hi) hc (hw i hi)

/-- Goodness is upward closed only among offsets giving this level. -/
theorem forward_charge {q L d : ℕ} {G : ℕ → Prop} [DecidablePred G]
    {w g : ℕ → ℝ} {p τ ν Δ : ℝ}
    (hd : 1 ≤ d) (hdL : d ≤ L) (_hLq : L ≤ q)
    (hp : 0 < p) (hτ : 0 < τ) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (hshort : (d : ℝ) * ν * p ≤ τ) (hlong : (L : ℝ) * ν * p ≤ 2 * τ)
    (hmono : ∀ i ∈ Ico (q - L) q, ∀ j ∈ Ico (q - L) q, i ≤ j → G i → G j)
    (hw : ∀ i ∈ Ico (q - L) q, 0 ≤ w i)
    (hmass : (d : ℝ) * (∑ i ∈ Ico (q - L) q, w i) ≤
      Real.exp 4 * (L : ℝ) * (∑ i ∈ Ico (q - d) q, w i))
    (hg : ∀ i ∈ Ico (q - d) q, G i → τ * Δ ≤ g i) :
    (∑ i ∈ (Ico (q - L) q).filter G, w i * p * Δ) * (d * ν) ≤
      2 * Real.exp 4 * ∑ i ∈ (Ico (q - d) q).filter G, w i * g i := by
  let full := Ico (q - L) q
  let sub := Ico (q - d) q
  change (∑ i ∈ full.filter G, w i * p * Δ) * (d * ν) ≤ 2 * Real.exp 4 * ∑ i ∈ sub.filter G, w i * g i
  have hsub : sub ⊆ full := by
    intro i hi
    exact mem_Ico.mpr ⟨(Nat.sub_le_sub_left hdL q).trans (mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2⟩
  have hfactor : 1 ≤ 2 * Real.exp 4 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num))
  by_cases hearly : ∃ i ∈ full, G i ∧ i ∉ sub
  · -- An earlier good atom forces the whole final window to be good.
    obtain ⟨i, hi, hGi, hout⟩ := hearly
    have hall : ∀ j ∈ sub, G j := by
      intro j hj
      refine hmono i hi j (hsub hj) ?_ hGi
      by_contra h
      exact hout (mem_Ico.mpr ⟨(mem_Ico.mp hj).1.trans (lt_of_not_ge h).le,
        (mem_Ico.mp hi).2⟩)
    have hfilter : sub.filter G = sub := filter_eq_self.mpr hall
    have hgoodMass : (d : ℝ) * (∑ j ∈ full.filter G, w j) ≤
        Real.exp 4 * L * (∑ j ∈ sub, w j) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_pos.mpr hd).le) hmass
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hw j hj
    have hsubMass : 0 ≤ ∑ j ∈ sub, w j := sum_nonneg fun j hj => hw j (hsub hj)
    have hgain : (∑ j ∈ sub, w j) * (τ * Δ) ≤ ∑ j ∈ sub, w j * g j := by
      rw [sum_mul]
      exact sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hg j hj (hall j hj)) (hw j (hsub hj))
    rw [hfilter, ← sum_mul, ← sum_mul]
    calc
      _ = (d * ∑ j ∈ full.filter G, w j) * (ν * p * Δ) := by ring
      _ ≤ (Real.exp 4 * L * ∑ j ∈ sub, w j) * (ν * p * Δ) :=
        mul_le_mul_of_nonneg_right hgoodMass (mul_nonneg (mul_nonneg hν.le hp.le) hΔ)
      _ = (L * ν * p) * (Real.exp 4 * (∑ j ∈ sub, w j) * Δ) := by ring
      _ ≤ (2 * τ) * (Real.exp 4 * (∑ j ∈ sub, w j) * Δ) :=
        mul_le_mul_of_nonneg_right hlong
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hsubMass) hΔ)
      _ = 2 * Real.exp 4 * ((∑ j ∈ sub, w j) * (τ * Δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain (zero_le_one.trans hfactor)
  · -- Each good atom pays for itself, even if the window straddles a threshold.
    have heq : full.filter G = sub.filter G := by
      ext i
      simp only [mem_filter]
      exact ⟨fun ⟨hi, hGi⟩ => ⟨Classical.byContradiction fun h => hearly ⟨i, hi, hGi, h⟩, hGi⟩,
        fun ⟨hi, hGi⟩ => ⟨hsub hi, hGi⟩⟩
    rw [heq, sum_mul, mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨his, hGi⟩ := mem_filter.mp hi
    have hwi := hw i (hsub his)
    have hgi := hg i his hGi
    calc
      _ = w i * (d * ν * p * Δ) := by ring
      _ ≤ w i * g i := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hshort hΔ).trans hgi) hwi
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hwi ((mul_nonneg hτ.le hΔ).trans hgi))
        hfactor

/-- The reverse comparison only needs the cardinality of the good window. -/
theorem reverse_charge_of_card {s : Finset ℕ} {d : ℕ}
    {w g : ℕ → ℝ} {a r M τ ν Δ : ℝ}
    (hs : s.card = d) (ha : 0 < a) (hr : 0 < r)
    (hτ : 0 < τ) (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hM : M ≤ 3 * τ / r)
    (hw : ∀ i ∈ s, a * ν ≤ w i) (hg : ∀ i ∈ s, τ * Δ ≤ g i) :
    (M * Δ) * (d * ν) ≤ (3 / (a * r)) * ∑ i ∈ s, w i * g i := by
  have hgain := window_gain hs (mul_nonneg hτ.le hΔ)
    (fun i hi => (mul_nonneg ha.le hν.le).trans (hw i hi)) hw hg
  calc
    _ ≤ (3 / (a * r)) * (d * (a * ν * (τ * Δ))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hr)]
      calc
        _ = M * r * (a * Δ * (d * ν)) := by ring
        _ ≤ 3 * τ * (a * Δ * (d * ν)) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp hM)
            (mul_nonneg (mul_nonneg ha.le hΔ) (mul_nonneg (Nat.cast_nonneg d) hν.le))
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain (div_nonneg (by norm_num) (mul_pos ha hr).le)

/-- Take the first reverse atom to have index `q`. -/
theorem reverse_charge {q d : ℕ} {w g : ℕ → ℝ} {a r M τ ν Δ : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hτ : 0 < τ) (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hM : M ≤ 3 * τ / r)
    (hw : ∀ i ∈ Ico q (q + d), a * ν ≤ w i)
    (hg : ∀ i ∈ Ico q (q + d), τ * Δ ≤ g i) :
    (M * Δ) * (d * ν) ≤ (3 / (a * r)) * ∑ i ∈ Ico q (q + d), w i * g i :=
  reverse_charge_of_card (by rw [Nat.card_Ico, Nat.add_sub_cancel_left]) ha hr hτ hν hΔ hM hw hg

end Traffic.V2

#print axioms Traffic.V2.forward_charge
#print axioms Traffic.V2.reverse_charge_of_card
#print axioms Traffic.V2.reverse_charge
