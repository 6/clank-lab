import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

/-! The first-order expansion of a finite product of integral powers of p-adic units. -/

namespace LocalFewnomial

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

private structure FirstOrder (δ : ℝ) (u s : ℚ_[p]) : Prop where
  unit_close : ‖u - 1‖ ≤ δ
  linear_small : ‖s‖ ≤ δ
  error_small : ‖u - 1 - s‖ ≤ δ ^ 2

private theorem padic_norm_add_le_of_le {a b : ℚ_[p]} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

variable {δ : ℝ} {u v s t : ℚ_[p]}

private theorem FirstOrder.one (hδ : 0 ≤ δ) : FirstOrder δ (1 : ℚ_[p]) 0 := by
  exact ⟨by simpa using hδ, by simpa using hδ, by simpa using sq_nonneg δ⟩

private theorem FirstOrder.norm_eq_one (h : FirstOrder δ u s) (hδ : δ < 1) : ‖u‖ = 1 := by
  have hlt : ‖u - 1‖ < 1 := h.unit_close.trans_lt hδ
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖u - 1‖ := by
    simpa only [norm_one] using hlt.ne'
  calc
    ‖u‖ = ‖1 + (u - 1)‖ := by
      congr 1
      ring
    _ = 1 := by rw [Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hlt.le]

private theorem FirstOrder.mul (hu : FirstOrder δ u s) (hv : FirstOrder δ v t)
    (hδ : δ < 1) : FirstOrder δ (u * v) (s + t) := by
  refine ⟨?_, padic_norm_add_le_of_le hu.linear_small hv.linear_small, ?_⟩
  · have h : ‖u * (v - 1)‖ ≤ δ := by
      rw [norm_mul, hu.norm_eq_one hδ, one_mul]
      exact hv.unit_close
    rw [show u * v - 1 = (u - 1) + u * (v - 1) by ring]
    exact padic_norm_add_le_of_le hu.unit_close h
  · have h : ‖(u - 1) * (v - 1)‖ ≤ δ ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul hu.unit_close hv.unit_close (norm_nonneg _)
        ((norm_nonneg _).trans hu.unit_close)
    rw [show u * v - 1 - (s + t) =
        (u - 1 - s) + (v - 1 - t) + (u - 1) * (v - 1) by ring]
    exact padic_norm_add_le_of_le (padic_norm_add_le_of_le hu.error_small hv.error_small) h

private theorem FirstOrder.inv (h : FirstOrder δ u s) (hδ : δ < 1) :
    FirstOrder δ u⁻¹ (-s) := by
  have hu0 : u ≠ 0 := by
    intro heq
    simpa [heq] using h.norm_eq_one hδ
  have hninv : ‖u⁻¹‖ = 1 := by rw [norm_inv, h.norm_eq_one hδ, inv_one]
  refine ⟨?_, by simpa only [norm_neg] using h.linear_small, ?_⟩
  · have hfactor : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by
      field_simp [hu0]
      ring
    rw [hfactor, norm_mul, norm_neg, hninv, mul_one]
    exact h.unit_close
  · have hsq : ‖(u - 1) ^ 2 * u⁻¹‖ ≤ δ ^ 2 := by
      rw [norm_mul, hninv, mul_one, norm_pow, pow_two, pow_two]
      exact mul_le_mul h.unit_close h.unit_close (norm_nonneg _)
        ((norm_nonneg _).trans h.unit_close)
    have herr : ‖-(u - 1 - s)‖ ≤ δ ^ 2 := by simpa only [norm_neg] using h.error_small
    rw [show u⁻¹ - 1 - (-s) = -(u - 1 - s) + (u - 1) ^ 2 * u⁻¹ by
      field_simp [hu0]
      ring]
    exact padic_norm_add_le_of_le herr hsq

private theorem FirstOrder.pow (h : FirstOrder δ u s) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (n : ℕ) : FirstOrder δ (u ^ n) ((n : ℚ_[p]) * s) := by
  induction n with
  | zero => simpa using (FirstOrder.one (p := p) hδ₀)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h hδ₁

private theorem FirstOrder.zpow (h : FirstOrder δ u s) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (e : ℤ) : FirstOrder δ (u ^ e) ((e : ℚ_[p]) * s) := by
  cases e with
  | ofNat n =>
    change FirstOrder δ (u ^ (n : ℤ)) (((n : ℤ) : ℚ_[p]) * s)
    simpa only [zpow_natCast, Int.cast_natCast] using h.pow hδ₀ hδ₁ n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl,
      zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact (h.pow hδ₀ hδ₁ (n + 1)).inv hδ₁

/-- Over any finite set of nodes of norm at most `δ < 1`, a product of integral
powers of `1 + Y i` agrees with its linear expansion up to norm `δ ^ 2`. -/
theorem norm_prod_zpow_one_add_sub_linear_le {ι : Type*} (I : Finset ι)
    (Y : ι → ℚ_[p]) (e : ι → ℤ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hY : ∀ i ∈ I, ‖Y i‖ ≤ δ) :
    ‖(∏ i ∈ I, (1 + Y i) ^ e i) - 1 - ∑ i ∈ I, (e i : ℚ_[p]) * Y i‖ ≤ δ ^ 2 := by
  classical
  suffices h : FirstOrder δ (∏ i ∈ I, (1 + Y i) ^ e i)
      (∑ i ∈ I, (e i : ℚ_[p]) * Y i) from h.error_small
  induction I using Finset.induction_on with
  | empty => simpa using (FirstOrder.one (p := p) hδ₀)
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hsmall : ‖Y i‖ ≤ δ := hY i (Finset.mem_insert_self i I)
    have hbase : FirstOrder δ (1 + Y i) (Y i) := by
      have h : 1 + Y i - 1 = Y i := by ring
      exact ⟨by rwa [h], hsmall, by simpa only [h, sub_self, norm_zero] using sq_nonneg δ⟩
    exact (hbase.zpow hδ₀ hδ₁ (e i)).mul
      (ih fun j hj => hY j (Finset.mem_insert_of_mem hj)) hδ₁

/-- The first-order product estimate indexed by a finite type, including an empty type. -/
theorem norm_fintype_prod_zpow_one_add_sub_linear_le {ι : Type*} [Fintype ι]
    (Y : ι → ℚ_[p]) (e : ι → ℤ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hY : ∀ i, ‖Y i‖ ≤ δ) :
    ‖(∏ i, (1 + Y i) ^ e i) - 1 - ∑ i, (e i : ℚ_[p]) * Y i‖ ≤ δ ^ 2 :=
  norm_prod_zpow_one_add_sub_linear_le Finset.univ Y e hδ₀ hδ₁ (fun i _ => hY i)

end LocalFewnomial
