import PadicCircuits.PrincipalUnits
import PadicCircuits.ProductCongruence
import Mathlib.Analysis.Normed.Group.Ultra

/-! Finite powers detect the norm of a circuit product on a rational annulus. -/

namespace LocalFewnomial

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- The linear contribution from a finite positive power of the factors. -/
noncomputable def normalizedPowerSum (I : Finset ι) (x : ι → ℚ_[p]) (e : ι → ℤ)
    (M : ℕ) : ℚ_[p] :=
  (∑ i ∈ I, (e i : ℚ_[p]) * ((1 + x i) ^ M - 1)) / (M : ℚ_[p])

/-- Products and arbitrary integer powers preserve the principal-unit disk. -/
theorem norm_prod_zpow_sub_one_le (I : Finset ι) (x : ι → ℚ_[p]) (e : ι → ℤ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hx : ∀ i ∈ I, ‖x i‖ ≤ δ) :
    ‖(∏ i ∈ I, (1 + x i) ^ e i) - 1‖ ≤ δ := by
  let S := ∑ i ∈ I, (e i : ℚ_[p]) * x i
  have hS : ‖S‖ ≤ δ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ₀
    intro i hi
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans (hx i hi)
  let U := ∏ i ∈ I, (1 + x i) ^ e i
  have herr : ‖U - 1 - S‖ ≤ δ ^ 2 :=
    norm_prod_zpow_one_add_sub_linear_le I x e hδ₀ hδ₁ hx
  have hsquare : δ ^ 2 ≤ δ := by
    rw [pow_two]
    exact mul_le_of_le_one_right hδ₀ hδ₁.le
  calc
    ‖U - 1‖ = ‖(U - 1 - S) + S‖ := by rw [sub_add_cancel]
    _ ≤ max ‖U - 1 - S‖ ‖S‖ := Padic.nonarchimedean _ _
    _ ≤ δ := max_le (herr.trans hsquare) hS

/-- The scaled error in the finite linearization is at most |M| |p|². -/
theorem norm_normalized_power_error (hp : 2 < p) (I : Finset ι)
    (x : ι → ℚ_[p]) (e : ι → ℤ) (hx : ∀ i ∈ I, ‖x i‖ ≤ ‖(p : ℚ_[p])‖)
    (M : ℕ) (hM : 0 < M) :
    ‖(((∏ i ∈ I, (1 + x i) ^ e i) ^ M - 1) / (M : ℚ_[p])) -
      normalizedPowerSum I x e M‖ ≤ ‖(M : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ 2 := by
  let Y (i : ι) := (1 + x i) ^ M - 1
  let δ := ‖(M : ℚ_[p])‖ * ‖(p : ℚ_[p])‖
  have hMpos : 0 < ‖(M : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
  have hMle : ‖(M : ℚ_[p])‖ ≤ 1 := by
    exact_mod_cast Padic.norm_int_le_one (p := p) (M : ℤ)
  have hδ₀ : 0 ≤ δ := mul_nonneg hMpos.le (norm_nonneg _)
  have hδ₁ : δ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) hMle).trans_lt Padic.norm_p_lt_one
  have hY (i : ι) (hi : i ∈ I) : ‖Y i‖ ≤ δ := by
    have hin : ‖1 + x i - 1‖ ≤ ‖(p : ℚ_[p])‖ := by simpa using hx i hi
    simpa [Y, δ] using (norm_pow_sub_one_of_principal_unit hp hin M).trans_le
      (mul_le_mul_of_nonneg_left (by simpa using hx i hi) hMpos.le)
  have hprod : (∏ i ∈ I, (1 + x i) ^ e i) ^ M = ∏ i ∈ I, (1 + Y i) ^ e i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Y, add_sub_cancel]
    rw [← zpow_natCast, ← zpow_natCast (1 + x i) M, ← zpow_mul, ← zpow_mul, Int.mul_comm]
  have herr := norm_prod_zpow_one_add_sub_linear_le I Y e hδ₀ hδ₁ hY
  rw [normalizedPowerSum, hprod, div_sub_div_same, norm_div]
  apply (div_le_iff₀ hMpos).mpr
  calc
    _ ≤ δ ^ 2 := herr
    _ = ‖(M : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ 2 * ‖(M : ℚ_[p])‖ := by dsimp [δ]; ring

/-- A finite power giving a signal above the error threshold determines
the exact distance of the original product from one. -/
theorem norm_product_eq_normalized_power_sum (hp : 2 < p) (I : Finset ι)
    (x : ι → ℚ_[p]) (e : ι → ℤ) (hx : ∀ i ∈ I, ‖x i‖ ≤ ‖(p : ℚ_[p])‖)
    (M : ℕ) (hM : 0 < M)
    (hlarge : ‖(M : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ 2 < ‖normalizedPowerSum I x e M‖) :
    ‖(∏ i ∈ I, (1 + x i) ^ e i) - 1‖ = ‖normalizedPowerSum I x e M‖ := by
  let U := ∏ i ∈ I, (1 + x i) ^ e i
  have hU : ‖U - 1‖ ≤ ‖(p : ℚ_[p])‖ :=
    norm_prod_zpow_sub_one_le I x e (norm_nonneg _) Padic.norm_p_lt_one hx
  have hMpos : 0 < ‖(M : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
  have hscaled : ‖(U ^ M - 1) / (M : ℚ_[p])‖ = ‖U - 1‖ := by
    rw [norm_div, norm_pow_sub_one_of_principal_unit hp hU M, mul_div_cancel_left₀ _ hMpos.ne']
  have herr := (norm_normalized_power_error hp I x e hx M hM).trans_lt hlarge
  exact hscaled.symm.trans (Padic.norm_eq_of_norm_sub_lt_right herr)

/-- At a root the constant term is measured directly in the original field. -/
theorem norm_constant_of_root_of_large_power_sum (hp : 2 < p) (I : Finset ι)
    (x : ι → ℚ_[p]) (e : ι → ℤ) (hx : ∀ i ∈ I, ‖x i‖ ≤ ‖(p : ℚ_[p])‖)
    (M : ℕ) (hM : 0 < M) (C : ℚ_[p])
    (hroot : C * (∏ i ∈ I, (1 + x i) ^ e i) = 1)
    (hlarge : ‖(M : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ 2 < ‖normalizedPowerSum I x e M‖) :
    ‖C - 1‖ = ‖normalizedPowerSum I x e M‖ := by
  let U := ∏ i ∈ I, (1 + x i) ^ e i
  have hU : ‖U - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact (norm_prod_zpow_sub_one_le I x e (norm_nonneg _) Padic.norm_p_lt_one hx).trans_lt
      Padic.norm_p_lt_one
  have hUnit : ‖U‖ = 1 := (Padic.norm_eq_of_norm_sub_lt_right hU).trans (norm_one)
  have hid : (C - 1) * U = -(U - 1) := by
    rw [sub_mul, show C * U = 1 from hroot, one_mul]
    abel
  have hn := congrArg norm hid
  rw [norm_mul, hUnit, mul_one, norm_neg] at hn
  exact hn.trans (norm_product_eq_normalized_power_sum hp I x e hx M hM hlarge)

end LocalFewnomial
