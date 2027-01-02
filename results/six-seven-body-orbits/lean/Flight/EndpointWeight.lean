import Flight.Payments

/-! # A single integrable weight for all fast shells on a visit

The cubic speed cost is largest near the endpoints. Arctangent
primitives allow both endpoint contributions to be integrated with
no selection, shell count or regularity assumptions on the fast set. -/

noncomputable section
namespace SixSeven.Flight
open Set MeasureTheory
open scoped ENNReal

variable {a b e t k r v w C D : ℝ}

def kernel (k e t : ℝ) : ℝ := k/(1+((t-e)*k)^2)

lemma kernel_nonneg (hk : 0 < k) (e t : ℝ) : 0 ≤ kernel k e t := by
  unfold kernel
  positivity

lemma kernel_cont (k e : ℝ) : Continuous (kernel k e) :=
  continuous_const.div (continuous_const.add
    (((continuous_id.sub continuous_const).mul continuous_const).pow 2)) fun _ => by positivity

lemma kernel_integral (_hab : a ≤ b) (k e : ℝ) :
    (∫ t in a..b, kernel k e t) ≤ Real.pi := by
  let F := fun t : ℝ => Real.arctan ((t-e)*k)
  have hd (t : ℝ) : HasDerivAt F (kernel k e t) t := by
    apply ((((hasDerivAt_id' t).sub_const e).mul_const k).arctan).congr_deriv
    simp [kernel,div_eq_mul_inv,mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((kernel_cont k e).intervalIntegrable a b)]
  unfold F
  linarith [Real.arctan_lt_pi_div_two ((b-e)*k),Real.neg_pi_div_two_lt_arctan ((a-e)*k)]

def endWeight (k a b t : ℝ) := kernel k a t + kernel k b t

lemma weight_integral (hab : a ≤ b) (hk : 0 < k) (hC : 0 ≤ C) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (C*endWeight k a b t)) ≤ ENNReal.ofReal (C*(2*Real.pi)) := by
  have hc : Continuous (fun t => C*endWeight k a b t) :=
    continuous_const.mul ((kernel_cont k a).add (kernel_cont k b))
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul]
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC
    unfold endWeight
    rw [intervalIntegral.integral_add ((kernel_cont k a).intervalIntegrable _ _)
      ((kernel_cont k b).intervalIntegrable _ _)]
    linarith [kernel_integral hab k a,kernel_integral hab k b]
  exact Filter.Eventually.of_forall fun t => mul_nonneg hC
    (add_nonneg (kernel_nonneg hk _ _) (kernel_nonneg hk _ _))

lemma cube_kernel (_hv : 0 < v) (hr : 0 < r) (hw : 0 ≤ w) (hc : w ≤ C*v)
    (hd : |t-e| *w ≤ D*r) :
    w^3 ≤ (C^3+C*D^2)*v^2*r*kernel (v/r) e t := by
  have h₁ := pow_le_pow_left₀ hw hc 3
  have h₂ := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow,sq_abs] at h₂
  have h₃ := mul_le_mul h₂ hc hw (sq_nonneg _)
  unfold kernel
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg r),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg v)]

theorem cube_weight (hv : 0 < v) (hr : 0 < r) (hw : 0 ≤ w) (hc : w ≤ C*v)
    (ht : t ∈ Icc a b) (hd : (b-t)*w ≤ D*r ∨ (t-a)*w ≤ D*r) :
    w^3 ≤ (C^3+C*D^2)*v^2*r*endWeight (v/r) a b t := by
  have hk := div_pos hv hr
  have hC := nonneg_of_mul_nonneg_left (hw.trans hc) hv
  unfold endWeight
  rcases hd with hd|hd
  · exact (cube_kernel hv hr hw hc (e := b) (t := t) (D := D)
      (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kernel_nonneg hk _ _)) (by positivity))
  exact (cube_kernel hv hr hw hc (e := a) (t := t) (D := D)
    (by rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)])).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kernel_nonneg hk _ _)) (by positivity))

end SixSeven.Flight
