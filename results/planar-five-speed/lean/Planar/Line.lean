import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two finite-interval bounds along a straight line

The interval integrals use Lebesgue measure on ℝ. The absolute values allow
either ordering of the endpoints. We change variables to spatial displacement
and split the integral on the positive half of a symmetric interval at `d`.
-/

set_option autoImplicit false

namespace Planar.Line

open MeasureTheory Set

/-- Distance to the origin along a straight line of speed `g`, with closest
approach `d` at time `t₀`. -/
noncomputable def length (d g t₀ t : ℝ) : ℝ :=
  Real.sqrt (d ^ 2 + g ^ 2 * (t - t₀) ^ 2)

private noncomputable def profile (d p x : ℝ) : ℝ :=
  Real.sqrt (d ^ 2 + x ^ 2) ^ p

private theorem core_le (d x : ℝ) : d ≤ Real.sqrt (d ^ 2 + x ^ 2) := by
  calc
    d ≤ |d| := le_abs_self _
    _ = Real.sqrt (d ^ 2) := (Real.sqrt_sq_eq_abs d).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg x))

private theorem displacement_le (d x : ℝ) : |x| ≤ Real.sqrt (d ^ 2 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs x]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg d))

variable {d g p α R : ℝ}

private theorem profile_continuous (hd : 0 < d) (p : ℝ) : Continuous (profile d p) := by
  unfold profile
  exact (by fun_prop : Continuous (fun x : ℝ => Real.sqrt (d ^ 2 + x ^ 2))).rpow_const
    fun x => Or.inl (hd.trans_le (core_le d x)).ne'

private theorem profile_nonneg (d p x : ℝ) : 0 ≤ profile d p x :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- Integrability on finite intervals holds for all real powers. -/
theorem intervalIntegrable_length_rpow (hd : 0 < d) (g t₀ p a b : ℝ) :
    IntervalIntegrable (fun t => length d g t₀ t ^ p) volume a b := by
  have h := (profile_continuous hd p).comp
    (by fun_prop : Continuous (fun t : ℝ => g * (t - t₀)))
  simpa only [Function.comp_def, profile, mul_pow, length] using h.intervalIntegrable a b (μ := volume)

/-- Bound the inner part by the constant `d^p`, then integrate the power
on the outer part, where the distance is at least the displacement. -/
private theorem half_bound (hd : 0 < d) (hR : d ≤ R) (hp : p < 0) (hp' : p ≠ -1) :
    (∫ x in (0 : ℝ)..R, profile d p x) ≤
      d ^ (p + 1) + (R ^ (p + 1) - d ^ (p + 1)) / (p + 1) := by
  have hc := profile_continuous hd p
  have hpow : ContinuousOn (fun x : ℝ => x ^ p) (Icc d R) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hd.trans_le hx.1).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d R)]
  apply add_le_add
  · calc
      _ ≤ ∫ _x in (0 : ℝ)..d, d ^ p :=
        intervalIntegral.integral_mono_on hd.le (hc.intervalIntegrable _ _)
          intervalIntegrable_const (fun x _ =>
            Real.rpow_le_rpow_of_nonpos hd (core_le d x) hp.le)
      _ = d ^ (p + 1) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.rpow_add_one hd.ne',
          mul_comm]
  · calc
      _ ≤ ∫ x in d..R, x ^ p := by
        apply intervalIntegral.integral_mono_on hR (hc.intervalIntegrable _ _)
          (hpow.intervalIntegrable_of_Icc hR)
        intro x hx
        exact Real.rpow_le_rpow_of_nonpos (hd.trans_le hx.1)
          ((le_abs_self x).trans (displacement_le d x)) hp.le
      _ = _ := integral_rpow (Or.inr ⟨hp', by
        rw [uIcc_of_le hR]
        exact fun h => hd.not_ge h.1⟩)

/-- Transform to displacement and bound by the integral over the enclosing
symmetric interval. -/
private theorem reduce_to_half (hd : 0 < d) (hg : 0 < g) (p : ℝ) {t₀ a b : ℝ}
    (ha : length d g t₀ a ≤ R) (hb : length d g t₀ b ≤ R) :
    |∫ t in a..b, length d g t₀ t ^ p| ≤
      2 * (∫ x in (0 : ℝ)..R, profile d p x) / g := by
  have hdisp (t : ℝ) (ht : length d g t₀ t ≤ R) : |g * (t - t₀)| ≤ R := by
    refine (displacement_le d _).trans ?_
    simpa only [mul_pow, length] using ht
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hdisp a ha)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hdisp b hb)
  have hR : -R ≤ R := ha₁.trans ha₂
  have hsub : uIoc (g * (a - t₀)) (g * (b - t₀)) ⊆ uIoc (-R) R := by
    rw [uIoc_of_le hR]
    exact Ioc_subset_Ioc (le_min ha₁ hb₁) (max_le ha₂ hb₂)
  have hc := profile_continuous hd p
  have heven : (∫ x in -R..0, profile d p x) = ∫ x in (0 : ℝ)..R, profile d p x := by
    simpa only [neg_zero, profile, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := R) (profile d p)).symm
  have hchange : (∫ t in a..b, length d g t₀ t ^ p) =
      (∫ x in g * (a - t₀)..g * (b - t₀), profile d p x) / g := by
    simpa only [← mul_sub, profile, length, mul_pow, smul_eq_mul, div_eq_inv_mul] using
      (intervalIntegral.integral_comp_mul_sub (a := a) (b := b) (profile d p) hg.ne' (g * t₀))
  rw [hchange, abs_div, abs_of_pos hg]
  apply div_le_div_of_nonneg_right _ hg.le
  calc
    _ ≤ |∫ x in -R..R, profile d p x| :=
      intervalIntegral.abs_integral_mono_interval hsub
        (Filter.Eventually.of_forall (profile_nonneg d p)) (hc.intervalIntegrable _ _)
    _ = _ := by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hR (profile_nonneg d p)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R), heven, two_mul]

theorem le_length (d g t₀ t : ℝ) : d ≤ length d g t₀ t := by
  unfold length
  rw [← mul_pow]
  exact core_le _ _

/-- The impulse bound is uniform in both time endpoints. Only positivity of
`α` is needed for this estimate. -/
theorem integral_neg_one_sub_le (hd : 0 < d) (hg : 0 < g) (hα : 0 < α)
    (t₀ a b : ℝ) :
    |∫ t in a..b, length d g t₀ t ^ (-1 - α)| ≤
      2 * (1 + 1 / α) * d ^ (-α) / g := by
  let R := max (length d g t₀ a) (length d g t₀ b)
  have ha : length d g t₀ a ≤ R := le_max_left _ _
  have hb : length d g t₀ b ≤ R := le_max_right _ _
  have hR := (le_length d g t₀ a).trans ha
  refine (reduce_to_half hd hg (-1 - α) ha hb).trans ?_
  apply div_le_div_of_nonneg_right _ hg.le
  have h := half_bound hd hR (p := -1 - α) (by linarith) (by linarith)
  rw [show -1 - α + 1 = -α by ring, div_neg, ← neg_div, neg_sub] at h
  calc
    _ ≤ 2 * (d ^ (-α) + d ^ (-α) / α) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hα.le))
      exact sub_le_self _ (Real.rpow_nonneg (hd.le.trans hR) _)
    _ = _ := by ring

/-- If both endpoint distances are at most `R`, the weaker singularity has
integral at most `2 R^(1-α) / ((1-α) g)`. -/
theorem integral_neg_le (hd : 0 < d) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1)
    {t₀ a b : ℝ} (ha : length d g t₀ a ≤ R) (hb : length d g t₀ b ≤ R) :
    |∫ t in a..b, length d g t₀ t ^ (-α)| ≤
      (2 / (1 - α)) * R ^ (1 - α) / g := by
  have hR := (le_length d g t₀ a).trans ha
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  refine (reduce_to_half hd hg (-α) ha hb).trans ?_
  apply div_le_div_of_nonneg_right _ hg.le
  have h := half_bound hd hR (p := -α) (by linarith) (by linarith)
  rw [show -α + 1 = 1 - α by ring] at h
  calc
    _ ≤ 2 * (R ^ (1 - α) / (1 - α)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine h.trans ?_
      rw [le_div_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
      linarith [mul_nonneg (Real.rpow_nonneg hd.le (1 - α)) hα.le]
    _ = _ := by ring

end Planar.Line
