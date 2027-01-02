import Ground
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A bounded function without negative frequencies whose real part is
largest at 0 has a derivative ic there with Re c ≥ 0. A bounded function
without negative and without positive frequencies has derivative 0. Both
follow from one test function, 1/(s+i)², and its dilations. -/
namespace NJL.Kernel
open MeasureTheory Filter Topology Complex
open scoped FourierTransform
noncomputable section

def k (s : ℝ) : ℂ := 1 / ((s:ℂ) + I) ^ 2

theorem ne (s : ℝ) : (s:ℂ) + I ≠ 0 := fun h => by simpa using congrArg im h

theorem sq_ne (s : ℝ) : (1:ℂ) + (s:ℂ) ^ 2 ≠ 0 := by
  have : (0:ℝ) < 1 + s ^ 2 := by positivity
  exact_mod_cast this.ne'

/-- The kernel is a positive one minus one with an extra power of decay. -/
theorem split (s : ℝ) : k s = 1 / (1 + (s:ℂ)^2) - 2 * ((1 + I * s) / (1 + (s:ℂ)^2)^2) := by
  have h1 := ne s
  have h2 := sq_ne s
  have h3 : (s:ℂ) - I ≠ 0 := fun h => by simpa using congrArg im h
  have e : 1 + (s:ℂ)^2 = (s + I) * (s - I) := by ring_nf; simp [add_comm]
  rw [k, e]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem k_cont : Continuous k := continuous_const.div
  ((continuous_ofReal.add continuous_const).pow 2) fun s => pow_ne_zero 2 (ne s)

theorem k_norm (s : ℝ) : ‖k s‖ = (1 + s^2)⁻¹ := by
  rw [k, norm_div, norm_one, norm_pow, one_div, ← normSq_eq_norm_sq]
  congr 1
  simp [normSq_apply]; ring

theorem k_int : Integrable k :=
  integrable_inv_one_add_sq.mono' k_cont.aestronglyMeasurable (ae_of_all _ fun s => (k_norm s).le)

/-- The function whose transform is the kernel. -/
def g (s : ℝ) : ℂ := ((max s 0 * Real.exp (-s) : ℝ) : ℂ)

theorem g_cont : Continuous g := by unfold g; fun_prop

theorem g_neg {s : ℝ} (h : s ≤ 0) : g s = 0 := by simp [g, max_eq_right h]

theorem g_pos {s : ℝ} (h : 0 ≤ s) : g s = s * exp (-s) := by simp [g, max_eq_left h]

theorem g_int : Integrable g := by
  refine Integrable.ofReal ?_
  have h := Real.GammaIntegral_convergent (s := 2) two_pos
  refine (integrable_indicator_iff measurableSet_Ioi |>.mpr h).congr (ae_of_all _ fun s => ?_)
  change _ = max s 0 * Real.exp (-s)
  by_cases hs : 0 < s
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), max_eq_left hs.le]
    norm_num [mul_comm]
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 by simpa using hs),
      max_eq_right (not_lt.mp hs), zero_mul]

/-- The Laplace transform of s, by the fundamental theorem of calculus. -/
theorem laplace {b : ℂ} (hb : b.re = 1) (hi : IntegrableOn (fun s : ℝ => (s:ℂ) * exp (-(b * s))) (Set.Ioi 0)) :
    ∫ s in Set.Ioi (0:ℝ), (s:ℂ) * exp (-(b * s)) = 1 / b ^ 2 := by
  have b0 : b ≠ 0 := fun h => by simp [h] at hb
  let F : ℝ → ℂ := fun s => -((s:ℂ) / b + 1 / b ^ 2) * exp (-(b * s))
  have d (s : ℝ) : HasDerivAt F ((s:ℂ) * exp (-(b * s))) s := by
    have h0 : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 s := ofRealCLM.hasDerivAt
    have h1 := ((h0.div_const b).add_const (1 / b^2)).neg
    have h2 := ((h0.const_mul b).neg).cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have lim : Tendsto F atTop (𝓝 0) := by
    have t1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have t0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have t := (t1.const_mul (‖b‖⁻¹)).add (t0.const_mul (‖b‖⁻¹ ^ 2))
    simp only [mul_zero, add_zero] at t
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop 0] with s hs
    have ne : ‖exp (-(b * s))‖ = Real.exp (-s) := by rw [norm_exp]; simp [hb]
    have : ‖(s:ℂ) / b + 1 / b^2‖ ≤ s * ‖b‖⁻¹ + ‖b‖⁻¹ ^ 2 := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_div, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hs, norm_one, div_eq_mul_inv,
        one_div, inv_pow]
    simp only [F]
    rw [norm_mul, norm_neg, ne]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => d s) hi lim]
  simp [F]

theorem g_transform (x : ℝ) : 𝓕 g x = -k (-(2 * Real.pi * x)) := by
  let b : ℂ := 1 + 2 * Real.pi * x * I
  have e : ∀ s : ℝ, exp (↑(-2 * Real.pi * s * x) * I) • g s =
      Set.indicator (Set.Ioi 0) (fun s : ℝ => (s:ℂ) * exp (-(b * s))) s := by
    intro s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), g_pos hs.le, smul_eq_mul, mul_left_comm,
        ← exp_add]
      congr 2
      simp only [b]; push_cast; ring
    · rw [Set.indicator_of_notMem (by simpa using hs), g_neg (not_lt.mp hs), smul_zero]
  have int : Integrable (Set.indicator (Set.Ioi 0) (fun s : ℝ => (s:ℂ) * exp (-(b * s)))) := by
    refine g_int.norm.mono' ?_ (ae_of_all _ fun s => ?_)
    · exact ((by fun_prop : Continuous fun s : ℝ => (s:ℂ) * exp (-(b * s))).aestronglyMeasurable
        ).indicator measurableSet_Ioi
    · rw [← e, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [e]
  rw [integral_indicator measurableSet_Ioi,
    laplace (by simp [b]) ((integrable_indicator_iff measurableSet_Ioi).mp int), k]
  have h : ((-(2 * Real.pi * x) : ℝ) : ℂ) + I = I * b := by
    simp only [b]; push_cast; ring_nf; simp
  rw [h, mul_pow, I_sq]
  simp

/-- The kernel has no frequencies w ≥ 0. -/
theorem k_negative : Ground.Negative k where
  cont := k_cont
  integrable := k_int
  zero w hw := by
    have p : (0:ℝ) < 2 * Real.pi := by positivity
    have int : Integrable (𝓕 g) := by
      have : 𝓕 g = fun x => -k (-(2 * Real.pi) * x) := by
        ext x; rw [g_transform]; congr 2; ring
      rw [this]
      exact (k_int.comp_mul_left' (neg_ne_zero.mpr p.ne')).neg
    have h := congrFun (g_cont.fourierInv_fourier_eq g_int int) (-w)
    rw [g_neg (neg_nonpos.mpr hw), Real.fourierInv_eq'] at h
    have h2 := Measure.integral_comp_mul_left (fun t : ℝ => k t * exp (↑(t * w) * I)) (-(2 * Real.pi))
    have h3 : ∫ x : ℝ, k (-(2 * Real.pi) * x) * exp (↑(-(2 * Real.pi) * x * w) * I) = 0 := by
      rw [← neg_eq_zero, ← integral_neg, ← h]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [g_transform, smul_eq_mul]
      rw [show -(2 * Real.pi * x) = -(2 * Real.pi) * x by ring, mul_neg, mul_comm]
      congr 4
      simp; ring
    rw [h3] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left (abs_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr p.ne')))

/-- Dilations keep the property. -/
theorem dilate {f : ℝ → ℂ} (hf : Ground.Negative f) {e : ℝ} (he : 0 < e) :
    Ground.Negative fun t => f (t / e) where
  cont := hf.cont.comp (continuous_id.div_const e)
  integrable := hf.integrable.comp_div he.ne'
  zero w hw := by
    have h := Measure.integral_comp_div (fun s : ℝ => f s * exp (↑(s * (e * w)) * I)) e
    rw [hf.zero _ (mul_nonneg he.le hw), smul_zero] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    congr 4
    field_simp

/-- A bounded function that vanishes at 0 and has a derivative there. -/
theorem linear_bound {v : ℝ → ℂ} {M : ℝ} (hM : ∀ t, ‖v t‖ ≤ M) (v0 : v 0 = 0) {m : ℂ}
    (hv : HasDerivAt v m 0) : ∃ C, ∀ t, ‖v t‖ ≤ C * |t| := by
  have h := (hasDerivAt_iff_isLittleO.mp hv).def one_pos
  obtain ⟨d, hd, near⟩ := Metric.eventually_nhds_iff.mp h
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨‖m‖ + 1 + M / d, fun t => ?_⟩
  have t0 := abs_nonneg t
  by_cases ht : |t| < d
  · have := near (y := t) (by simpa using ht)
    simp only [v0, sub_zero, one_mul, Real.norm_eq_abs] at this
    have h2 : ‖v t‖ ≤ ‖v t - t • m‖ + ‖t • m‖ := by simpa using norm_add_le (v t - t • m) (t • m)
    rw [norm_smul, Real.norm_eq_abs] at h2
    have : 0 ≤ M / d * |t| := by positivity
    nlinarith
  · have h1 : M ≤ M / d * |t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (not_lt.mp ht) M0
    have : 0 ≤ (‖m‖ + 1) * |t| := by positivity
    nlinarith [hM t]

/-- Difference quotients against a kernel with one more power of decay. -/
theorem quotient {v : ℝ → ℂ} (vc : Continuous v) {M : ℝ} (hM : ∀ t, ‖v t‖ ≤ M) (v0 : v 0 = 0) {m : ℂ}
    (hv : HasDerivAt v m 0) {q : ℝ → ℂ} (qc : Continuous q)
    (hq : ∀ s, |s| * ‖q s‖ ≤ (1 + s^2)⁻¹) :
    Tendsto (fun e : ℝ => ∫ s, v (e * s) / e * q s) (𝓝[>] 0) (𝓝 (m * ∫ s : ℝ, (s:ℂ) * q s)) := by
  obtain ⟨C, hC⟩ := linear_bound hM v0 hv
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => C * (1 + s^2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul C) ?_
  · exact Eventually.of_forall fun e =>
      (((vc.comp (continuous_const.mul continuous_id)).div_const _).mul qc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine ae_of_all _ fun s => ?_
    have he : 0 < e := he
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg he.le]
    have h1 := hC (e * s)
    rw [abs_mul, abs_of_pos he] at h1
    have h2 : ‖v (e * s)‖ / e ≤ C * |s| := by
      rw [div_le_iff₀ he]; linarith
    have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1)
    calc _ ≤ C * |s| * ‖q s‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = C * (|s| * ‖q s‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq s) C0
  · refine ae_of_all _ fun s => ?_
    have h1 : HasDerivAt (fun e : ℝ => v (e * s)) (s • m) 0 := by
      have h2 : HasDerivAt (fun e : ℝ => e * s) s 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const s
      exact HasDerivAt.scomp (g₁ := v) (0:ℝ) (by simpa using hv) h2
    have h3 := h1.tendsto_slope_zero_right
    simp only [zero_add, zero_mul, v0, sub_zero] at h3
    have h4 := h3.mul_const (q s)
    refine (h4.congr fun e => ?_).trans_eq (by rw [real_smul]; ring_nf)
    rw [real_smul, ofReal_inv, div_eq_inv_mul]

/-- The second moment of the kernel. -/
def J : ℝ := ∫ s : ℝ, s^2 / (1 + s^2)^2

theorem moment_bound (s : ℝ) : s^2 / (1 + s^2)^2 ≤ (1 + s^2)⁻¹ := by
  rw [div_le_iff₀ (by positivity), pow_two (1 + s^2), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  linarith

theorem J_pos : 0 < J := by
  have c : Continuous fun s : ℝ => s^2 / (1 + s^2)^2 :=
    (continuous_pow 2).div (by fun_prop) fun s => by positivity
  have i : Integrable fun s : ℝ => s^2 / (1 + s^2)^2 :=
    integrable_inv_one_add_sq.mono' c.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (by positivity)]; exact moment_bound s)
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) c i (fun s => by positivity) (by norm_num)

section
variable {u : ℝ → ℂ} (uc : Continuous u) {M : ℝ} (hM : ∀ t, ‖u t‖ ≤ M)

include uc hM in
/-- A test against the dilated kernel, with the value at 0 subtracted. -/
theorem tested {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (f0 : ∫ t, f t = 0)
    (hu : ∀ e > 0, ∫ t, f (t / e) * u t = 0) {e : ℝ} (he : 0 < e) :
    ∫ s, (u 0 - u (e * s)) / e * f s = 0 := by
  have i1 : Integrable fun t => f (t / e) := fi.comp_div he.ne'
  have i2 : Integrable fun t => f (t / e) * u t := by
    refine (i1.norm.mul_const M).mono' (((fc.comp (continuous_id.div_const e)).mul uc
      ).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)
  have h0 : ∫ t, f (t / e) = 0 := by rw [Measure.integral_comp_div, f0, smul_zero]
  have h1 : ∫ t, f (t / e) * (u 0 - u t) = 0 := by
    simp only [mul_sub]
    rw [integral_sub (i1.mul_const _) i2, integral_mul_const, h0, hu e he, zero_mul, sub_zero]
  have h2 := Measure.integral_comp_div (fun s => f s * (u 0 - u (e * s))) e
  simp only [mul_div_cancel₀ _ he.ne'] at h2
  rw [h1, abs_of_pos he] at h2
  have h3 := (smul_eq_zero.mp h2.symm).resolve_left he.ne'
  have h4 : ∀ s, (u 0 - u (e * s)) / e * f s = f s * (u 0 - u (e * s)) * (e:ℂ)⁻¹ := fun s => by ring
  simp only [h4]
  rw [integral_mul_const, h3, zero_mul]

theorem k_zero : ∫ t, k t = 0 := by simpa using k_negative.zero 0 le_rfl

/-- The part of the kernel with extra decay. -/
def q (s : ℝ) : ℂ := (1 + I * s) / (1 + (s:ℂ)^2)^2

theorem q_cont : Continuous q := by
  unfold q
  exact (by fun_prop : Continuous fun s : ℝ => (1 + I * (s:ℂ))).div (by fun_prop)
    fun s => pow_ne_zero 2 (sq_ne s)

theorem den_norm (s : ℝ) : ‖(1 + (s:ℂ)^2)^2‖ = (1 + s^2)^2 := by
  rw [norm_pow, show (1:ℂ) + (s:ℂ)^2 = ((1 + s^2 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem q_bound (s : ℝ) : |s| * ‖q s‖ ≤ (1 + s^2)⁻¹ := by
  have n : ‖1 + I * (s:ℂ)‖ ^ 2 = 1 + s^2 := by
    rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  have h : |s| * ‖1 + I * (s:ℂ)‖ ≤ 1 + s^2 := by
    nlinarith [sq_nonneg (|s| - ‖1 + I * (s:ℂ)‖), sq_abs s]
  rw [q, norm_div, den_norm, ← mul_div_assoc, div_le_iff₀ (by positivity), pow_two (1 + s^2),
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact h

def odd (s : ℝ) : ℂ := (s:ℂ) / (1 + (s:ℂ)^2)^2

theorem odd_cont : Continuous odd := continuous_ofReal.div (by fun_prop)
  fun s => pow_ne_zero 2 (sq_ne s)

theorem odd_bound (s : ℝ) : |s| * ‖odd s‖ ≤ (1 + s^2)⁻¹ := by
  rw [odd, norm_div, den_norm, norm_real, Real.norm_eq_abs, ← mul_div_assoc, ← pow_two, sq_abs]
  exact moment_bound s

theorem odd_moment : ∫ s : ℝ, (s:ℂ) * odd s = J := by
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun s : ℝ => s^2 / (1 + s^2)^2))
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change (s:ℂ) * odd s = ((s^2 / (1 + s^2)^2 : ℝ) : ℂ)
  simp only [odd]; push_cast; ring

theorem moment_int {f : ℝ → ℂ} (fc : Continuous f) (fb : ∀ s, |s| * ‖f s‖ ≤ (1 + s^2)⁻¹) :
    Integrable fun s : ℝ => (s:ℂ) * f s :=
  integrable_inv_one_add_sq.mono' (continuous_ofReal.mul fc).aestronglyMeasurable
    (ae_of_all _ fun s => by rw [norm_mul, norm_real]; exact fb s)

theorem q_moment : ∫ s : ℝ, (s:ℂ) * q s = I * J := by
  have e (s : ℝ) : (s:ℂ) * q s = odd s + I * ((s:ℂ) * odd s) := by simp only [q, odd]; ring
  have i2 := (moment_int odd_cont odd_bound).const_mul I
  have i1 : Integrable odd := by
    refine ((moment_int q_cont q_bound).sub i2).congr (ae_of_all _ fun s => ?_)
    simp only [Pi.sub_apply, e]; ring
  have z : ∫ s : ℝ, odd s = 0 := by
    have h := integral_neg_eq_self odd volume
    have : ∀ s, odd (-s) = -odd s := fun s => by simp only [odd]; push_cast; ring
    simp only [this, integral_neg] at h
    exact self_eq_neg.mp h.symm
  simp only [e]
  rw [integral_add i1 i2, z, zero_add, integral_const_mul, odd_moment]

include uc hM

/-- No negative frequencies and the largest real part at 0. -/
theorem upward (free : ∀ f, Ground.Negative f → ∫ t, f t * u t = 0)
    (top : ∀ t, (u t).re ≤ (u 0).re) {c : ℂ} (d : HasDerivAt u (I * c) 0) : 0 ≤ c.re := by
  have vc : Continuous fun t => u 0 - u t := continuous_const.sub uc
  have vb : ∀ t, ‖u 0 - u t‖ ≤ 2 * M := fun t => (norm_sub_le _ _).trans (by linarith [hM 0, hM t])
  have vd : HasDerivAt (fun t => u 0 - u t) (-(I * c)) 0 := d.const_sub _
  have lim := quotient vc vb (sub_self _) vd q_cont q_bound
  rw [q_moment, show -(I * c) * (I * J) = c * J by ring_nf; simp] at lim
  have re := (continuous_re.tendsto _).comp lim
  have pos : 0 ≤ (c * J).re := by
    refine ge_of_tendsto re ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : 0 < e := he
    have z := tested uc hM k_cont k_int k_zero (fun e he => free _ (dilate k_negative he)) he
    have wb (s : ℝ) : ‖(u 0 - u (e * s)) / e‖ ≤ 2 * M / e := by
      rw [norm_div, norm_real, Real.norm_of_nonneg he.le]
      exact div_le_div_of_nonneg_right (vb _) he.le
    have wc : Continuous fun s : ℝ => (u 0 - u (e * s)) / e :=
      (vc.comp (continuous_const.mul continuous_id)).div_const _
    have i1 : Integrable fun s : ℝ => (u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2)) := by
      refine (integrable_inv_one_add_sq.const_mul (2 * M / e)).mono' (wc.mul
        (continuous_const.div (by fun_prop) sq_ne)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      rw [norm_mul, one_div,
        show ((1:ℂ) + (s:ℂ)^2)⁻¹ = (((1 + s^2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (wb s) (by positivity)
    have ik : Integrable fun s : ℝ => (u 0 - u (e * s)) / e * k s := by
      refine (k_int.norm.const_mul (2 * M / e)).mono' (wc.mul k_cont).aestronglyMeasurable
        (ae_of_all _ fun s => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (wb s) (norm_nonneg _)
    have key : ∀ s : ℝ, (u 0 - u (e * s)) / e * q s =
        2⁻¹ * ((u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2)) - (u 0 - u (e * s)) / e * k s) := by
      intro s
      rw [split, q]; ring
    have re1 : (∫ s : ℝ, (u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2))).re =
        ∫ s : ℝ, ((u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2))).re := (integral_re i1).symm
    change 0 ≤ (∫ s : ℝ, (u 0 - u (e * s)) / e * q s).re
    simp only [key]
    rw [integral_const_mul, integral_sub i1 ik, z, sub_zero,
      show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, re1]
    refine mul_nonneg (by norm_num) (integral_nonneg fun s => ?_)
    have r : (u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2)) =
        ((e⁻¹ * (1 + s^2)⁻¹ : ℝ) : ℂ) * (u 0 - u (e * s)) := by push_cast; ring
    change 0 ≤ ((u 0 - u (e * s)) / e * (1 / (1 + (s:ℂ)^2))).re
    rw [r, re_ofReal_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (top _))
  rw [re_mul_ofReal] at pos
  exact nonneg_of_mul_nonneg_left pos J_pos

/-- No negative and no positive frequencies. -/
theorem flat (free : ∀ f, Ground.Negative f → ∫ t, f t * u t = 0)
    (free' : ∀ f, Ground.Negative f → ∫ t, star (f t) * u t = 0) {m : ℂ}
    (d : HasDerivAt u m 0) : m = 0 := by
  have vc : Continuous fun t => u 0 - u t := continuous_const.sub uc
  have vb : ∀ t, ‖u 0 - u t‖ ≤ 2 * M := fun t => (norm_sub_le _ _).trans (by linarith [hM 0, hM t])
  have lim := quotient vc vb (sub_self _) (d.const_sub _) odd_cont odd_bound
  have ks : Continuous fun s => star (k s) := k_cont.star
  have ki : Integrable fun s => star (k s) := k_int.norm.mono' ks.aestronglyMeasurable
    (ae_of_all _ fun s => (norm_star _).le)
  have k0 : ∫ s, star (k s) = 0 := by
    have : ∫ s, star (k s) = star (∫ s, k s) := integral_conj
    rw [this, k_zero, star_zero]
  have zero : ∀ᶠ e : ℝ in 𝓝[>] 0, ∫ s, (u 0 - u (e * s)) / e * odd s = 0 := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : 0 < e := he
    have z1 := tested uc hM k_cont k_int k_zero (fun e he => free _ (dilate k_negative he)) he
    have z2 := tested uc hM ks ki k0 (fun e he => free' _ (dilate k_negative he)) he
    have wb (s : ℝ) : ‖(u 0 - u (e * s)) / e‖ ≤ 2 * M / e := by
      rw [norm_div, norm_real, Real.norm_of_nonneg he.le]
      exact div_le_div_of_nonneg_right (vb _) he.le
    have wc : Continuous fun s : ℝ => (u 0 - u (e * s)) / e :=
      (vc.comp (continuous_const.mul continuous_id)).div_const _
    have i {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) :
        Integrable fun s : ℝ => (u 0 - u (e * s)) / e * f s := by
      refine (fi.norm.const_mul (2 * M / e)).mono' (wc.mul fc).aestronglyMeasurable
        (ae_of_all _ fun s => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (wb s) (norm_nonneg _)
    have key : ∀ s : ℝ, (u 0 - u (e * s)) / e * odd s =
        (I / 4) * ((u 0 - u (e * s)) / e * k s - (u 0 - u (e * s)) / e * star (k s)) := by
      intro s
      have cs : star (k s) = 1 / (1 + (s:ℂ)^2) - 2 * ((1 - I * s) / (1 + (s:ℂ)^2)^2) := by
        rw [split]; simp [sub_eq_add_neg]
      have : odd s = I / 4 * (k s - star (k s)) := by
        rw [cs, split, odd]; ring_nf; simp
      rw [this]; ring
    simp only [key]
    rw [integral_const_mul, integral_sub (i k_cont k_int) (i ks ki), z1, z2, sub_zero, mul_zero]
  have h := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (zero.mono fun _ h => h.symm))
  rw [odd_moment] at h
  exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (ofReal_ne_zero.mpr J_pos.ne'))
end

#print axioms upward
#print axioms flat
end
end NJL.Kernel
