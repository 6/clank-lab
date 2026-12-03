import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option warningAsError true

open scoped BigOperators

namespace Nikova

/-- The coefficient correction at indices below `h` and the omitted tail at
indices at least `h` together use a single weighted real series. -/
theorem weighted_coefficient_error (r m : ℕ → ℝ) (s : ℝ) (h : ℕ)
    (hs : 1 ≤ s) (hw : Summable (fun i => |r i| * s ^ i))
    (hm : ∀ j, 1 ≤ j → j ≤ h → |m j| ≤ s⁻¹ ^ j) :
    |(∑' i, r i) - ∑ i ∈ Finset.range h, r i * (1 - m (h - i))| ≤
      (s ^ h)⁻¹ * ∑' i, |r i| * s ^ i := by
  let w (i : ℕ) : ℝ := |r i| * s ^ i
  let g (i : ℕ) : ℝ := (s ^ h)⁻¹ * w i
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hp (i : ℕ) : 1 ≤ s ^ i := by
    simpa using pow_le_pow_right₀ hs (Nat.zero_le i)
  have hr : Summable r := hw.of_norm_bounded (fun i => by
    rw [Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (hp i) (abs_nonneg (r i)))
  have hg : Summable g := hw.mul_left _
  have hhead :
      |∑ i ∈ Finset.range h, r i * m (h - i)| ≤ ∑ i ∈ Finset.range h, g i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    have ih : i < h := Finset.mem_range.mp hi
    have hweight : s⁻¹ ^ (h - i) = (s ^ h)⁻¹ * s ^ i := by
      rw [inv_pow, pow_sub₀ s hsne ih.le, mul_inv_rev, inv_inv, mul_comm]
    rw [abs_mul]
    calc
      |r i| * |m (h - i)| ≤ |r i| * s⁻¹ ^ (h - i) :=
        mul_le_mul_of_nonneg_left (hm _ (by omega) (Nat.sub_le _ _)) (abs_nonneg _)
      _ = g i := by
        rw [hweight]
        dsimp [g, w]
        ac_rfl
  have htail : |∑' i, r (i + h)| ≤ ∑' i, g (i + h) := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((summable_nat_add_iff h).2 hg).hasSum ?_
    intro i
    have hweight : 1 ≤ (s ^ h)⁻¹ * s ^ (i + h) := calc
      1 ≤ s ^ i := hp i
      _ = _ := by
        rw [pow_add, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hsne), mul_one]
    rw [Real.norm_eq_abs]
    calc
      |r (i + h)| = |r (i + h)| * 1 := (mul_one _).symm
      _ ≤ |r (i + h)| * ((s ^ h)⁻¹ * s ^ (i + h)) :=
        mul_le_mul_of_nonneg_left hweight (abs_nonneg _)
      _ = g (i + h) := by
        dsimp [g, w]
        ac_rfl
  have hsplit :
      (∑' i, r i) - ∑ i ∈ Finset.range h, r i * (1 - m (h - i)) =
        (∑ i ∈ Finset.range h, r i * m (h - i)) + ∑' i, r (i + h) := by
    rw [← hr.sum_add_tsum_nat_add h]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  calc
    _ ≤ |∑ i ∈ Finset.range h, r i * m (h - i)| + |∑' i, r (i + h)| :=
      abs_add_le _ _
    _ ≤ (∑ i ∈ Finset.range h, g i) + ∑' i, g (i + h) := add_le_add hhead htail
    _ = ∑' i, g i := hg.sum_add_tsum_nat_add h
    _ = _ := by
      change (∑' i, (s ^ h)⁻¹ * w i) = (s ^ h)⁻¹ * ∑' i, w i
      rw [tsum_mul_left]

/-- The exact long-middle positivity implication with `h = k + 1`. -/
theorem long_middle_positive (r m : ℕ → ℝ) (k : ℕ)
    (hw : Summable (fun i => |r i| * (3 / 2 : ℝ) ^ i))
    (hm : ∀ j, 1 ≤ j → j ≤ k + 1 → |m j| ≤ (2 / 3 : ℝ) ^ j)
    (hR : ((3 / 2 : ℝ) ^ (k + 1))⁻¹ * (∑' i, |r i| * (3 / 2 : ℝ) ^ i)
      < ∑' i, r i) :
    0 < ∑ i ∈ Finset.range (k + 1), r i * (1 - m (k + 1 - i)) := by
  have hinv : (3 / 2 : ℝ)⁻¹ = (2 / 3 : ℝ) := by norm_num
  have herr := weighted_coefficient_error r m (3 / 2) (k + 1) (by norm_num) hw
    (by simpa only [hinv] using hm)
  linarith [le_abs_self
    ((∑' i, r i) - ∑ i ∈ Finset.range (k + 1), r i * (1 - m (k + 1 - i)))]

/-- The log bounds on `R(1)` and its weighted coefficient sum imply the
strict gap required by the coefficient comparison. -/
theorem long_middle_positive_of_log_bounds (r m : ℕ → ℝ) (k : ℕ) (A Ds D1 : ℝ)
    (hw : Summable (fun i => |r i| * (3 / 2 : ℝ) ^ i))
    (hm : ∀ j, 1 ≤ j → j ≤ k + 1 → |m j| ≤ (2 / 3 : ℝ) ^ j)
    (hR : 0 < ∑' i, r i)
    (hlogR : -A - D1 ≤ Real.log (∑' i, r i))
    (hlogNorm : Real.log (∑' i, |r i| * (3 / 2 : ℝ) ^ i) ≤ (9 / 4 : ℝ) * A + Ds)
    (hgap : ((k + 1 : ℕ) : ℝ) * Real.log (3 / 2) > (13 / 4 : ℝ) * A + Ds + D1) :
    0 < ∑ i ∈ Finset.range (k + 1), r i * (1 - m (k + 1 - i)) := by
  apply long_middle_positive r m k hw hm
  have hbase : 0 < (3 / 2 : ℝ) := by norm_num
  have hpower :
      ((3 / 2 : ℝ) ^ (k + 1))⁻¹ =
        Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log (3 / 2))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hbase]
  have hexpR : Real.exp (-A - D1) ≤ ∑' i, r i := by
    simpa only [Real.exp_log hR] using Real.exp_le_exp.mpr hlogR
  calc
    _ ≤ ((3 / 2 : ℝ) ^ (k + 1))⁻¹ * Real.exp ((9 / 4 : ℝ) * A + Ds) :=
      mul_le_mul_of_nonneg_left (Real.le_exp_of_log_le hlogNorm)
        (inv_nonneg.mpr (pow_nonneg hbase.le _))
    _ = Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log (3 / 2)) + ((9 / 4 : ℝ) * A + Ds)) := by
      rw [hpower]
      exact (Real.exp_add _ _).symm
    _ < Real.exp (-A - D1) := Real.exp_lt_exp.mpr (by linarith)
    _ ≤ _ := hexpR


/-- The logarithmic lower bound used by all five long-middle ranges. -/
theorem two_fifths_lt_log_three_halves : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : 0 < (3 / 2 : ℝ))).2
  refine (Real.exp_bound' (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans_lt ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Quadratic coefficient bound after substituting the upper endpoint `H`
and the lower bound `64` for the square root of the dimension. -/
noncomputable def upperQuadraticCoefficient (H : ℕ) : ℝ :=
  1 + (2 * (H : ℝ) - 3) / 64 + (H : ℝ) ^ 2 / 8192

/-- Upper bound for the sum of both logarithmic remainders at a common
spectral parameter `C`. -/
noncomputable def upperLogRemainders (C : ℝ) : ℝ :=
  9 / 100 + C ^ 3 / 128 * ((81 / 16) / (1 - 9 * C / 64) + 1 / (1 - C / 16))

/-- The five rational comparisons from the long-middle range. The hypotheses
are the upper bounds supplied by the spectral estimates. -/
theorem long_middle_numeric_gap (h : ℕ) (A Ds D1 : ℝ)
    (hh : 17 ≤ h)
    (hA : ∀ H : ℕ, h ≤ H → A ≤ upperQuadraticCoefficient H)
    (hD : ∀ H : ℕ, h ≤ H → H ≤ 80 → Ds + D1 ≤ upperLogRemainders (2 + (H : ℝ) / 64))
    (hA7 : A ≤ 7) (hD4 : Ds + D1 ≤ upperLogRemainders 4) :
    (h : ℝ) * Real.log (3 / 2) > (13 / 4 : ℝ) * A + Ds + D1 := by
  have lower (L : ℕ) (hL : L ≤ h) :
      (L : ℝ) * (2 / 5) ≤ (h : ℝ) * Real.log (3 / 2) := calc
    _ ≤ (h : ℝ) * (2 / 5) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left two_fifths_lt_log_three_halves.le (Nat.cast_nonneg h)
  have interval (L H : ℕ) (q : ℝ) (hL : L ≤ h) (hH : h ≤ H) (h80 : H ≤ 80)
      (hq : (13 / 4 : ℝ) * upperQuadraticCoefficient H +
        upperLogRemainders (2 + (H : ℝ) / 64) < q) (hql : q ≤ (L : ℝ) * (2 / 5)) :
      (13 / 4 : ℝ) * A + Ds + D1 < (h : ℝ) * Real.log (3 / 2) := calc
    _ ≤ (13 / 4 : ℝ) * upperQuadraticCoefficient H + upperLogRemainders (2 + (H : ℝ) / 64) :=
      by linarith [hA H hH, hD H hH h80]
    _ < q := hq
    _ ≤ (L : ℝ) * (2 / 5) := hql
    _ ≤ _ := lower L hL
  by_cases h22 : h ≤ 22
  · exact interval 17 22 (33 / 5) hh h22 (by norm_num)
      (by norm_num [upperQuadraticCoefficient, upperLogRemainders]) (by norm_num)
  by_cases h32 : h ≤ 32
  · exact interval 23 32 8 (by omega) h32 (by norm_num)
      (by norm_num [upperQuadraticCoefficient, upperLogRemainders]) (by norm_num)
  by_cases h48 : h ≤ 48
  · exact interval 33 48 11 (by omega) h48 (by norm_num)
      (by norm_num [upperQuadraticCoefficient, upperLogRemainders]) (by norm_num)
  by_cases h80 : h ≤ 80
  · exact interval 49 80 17 (by omega) h80 (by norm_num)
      (by norm_num [upperQuadraticCoefficient, upperLogRemainders]) (by norm_num)
  calc
    _ ≤ (13 / 4 : ℝ) * 7 + upperLogRemainders 4 := by linarith
    _ < 30 := by norm_num [upperLogRemainders]
    _ ≤ (81 : ℝ) * (2 / 5) := by norm_num
    _ ≤ _ := lower 81 (by omega)

/-- The conditional long-middle result with the analytic and numerical
comparison steps discharged. -/
theorem long_middle_positive_of_spectral_bounds (r m : ℕ → ℝ) (k : ℕ) (A Ds D1 : ℝ)
    (hk : 16 ≤ k)
    (hw : Summable (fun i => |r i| * (3 / 2 : ℝ) ^ i))
    (hm : ∀ j, 1 ≤ j → j ≤ k + 1 → |m j| ≤ (2 / 3 : ℝ) ^ j)
    (hR : 0 < ∑' i, r i)
    (hlogR : -A - D1 ≤ Real.log (∑' i, r i))
    (hlogNorm : Real.log (∑' i, |r i| * (3 / 2 : ℝ) ^ i) ≤ (9 / 4 : ℝ) * A + Ds)
    (hA : ∀ H : ℕ, k + 1 ≤ H → A ≤ upperQuadraticCoefficient H)
    (hD : ∀ H : ℕ, k + 1 ≤ H → H ≤ 80 →
      Ds + D1 ≤ upperLogRemainders (2 + (H : ℝ) / 64))
    (hA7 : A ≤ 7) (hD4 : Ds + D1 ≤ upperLogRemainders 4) :
    0 < ∑ i ∈ Finset.range (k + 1), r i * (1 - m (k + 1 - i)) :=
  long_middle_positive_of_log_bounds r m k A Ds D1 hw hm hR hlogR hlogNorm
    (long_middle_numeric_gap (k + 1) A Ds D1 (by omega) hA hD hA7 hD4)

end Nikova

#print axioms Nikova.weighted_coefficient_error
#print axioms Nikova.long_middle_positive
#print axioms Nikova.long_middle_positive_of_log_bounds
#print axioms Nikova.two_fifths_lt_log_three_halves
#print axioms Nikova.long_middle_numeric_gap
#print axioms Nikova.long_middle_positive_of_spectral_bounds
