import Sliding
import SeedSpace

/- A normalized polynomial approximate identity with a geometric tail at
   every fixed positive distance. -/
noncomputable section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace KLPS

def base (t : ℝ) := 1 - t^2/9
def total (N : ℕ) := ∫ t in (-3 : ℝ)..3, base t ^ N
def kernel (N : ℕ) : Fn := fun t => (total N)⁻¹ * base t ^ N
def ratio (δ : ℝ) := base δ / base (δ/2)

lemma base_nn {t : ℝ} (h : t ∈ Icc (-3 : ℝ) 3) : 0 ≤ base t := by
  unfold base
  nlinarith [h.1,h.2]

lemma base_anti {t x : ℝ} (h : |x| ≤ |t|) : base t ≤ base x := by
  unfold base
  nlinarith [sq_le_sq.mpr h]

lemma base_pos {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) : 0 < base (δ/2) := by
  unfold base
  nlinarith

lemma ratio_mem {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) : 0 ≤ ratio δ ∧ ratio δ < 1 := by
  have hd := base_pos hδ h
  exact ⟨div_nonneg (base_nn (show δ ∈ Icc (-3 : ℝ) 3 from ⟨by linarith, by linarith⟩)) hd.le,
    (div_lt_one hd).mpr (by unfold base; nlinarith)⟩

lemma base_cont : Continuous base := by unfold base; fun_prop

lemma kernel_cont (N : ℕ) : Continuous (kernel N) :=
  continuous_const.mul (base_cont.pow N)

lemma total_lower {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) (N : ℕ) :
    δ * base (δ/2) ^ N ≤ total N := by
  have h₁ : -(δ/2) ≤ δ/2 := by linarith
  calc
    _ = ∫ _ in -(δ/2)..δ/2, base (δ/2) ^ N := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in -(δ/2)..δ/2, base t ^ N := by
      apply intervalIntegral.integral_mono_on h₁ intervalIntegrable_const
        ((base_cont.pow N).intervalIntegrable _ _)
      intro t ht
      exact pow_le_pow_left₀ (base_pos hδ h).le
        (base_anti ((abs_le.mpr ht).trans (le_abs_self _))) _
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_interval (by linarith) h₁ (by linarith)
        ?_ ((base_cont.pow N).intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg (base_nn (Ioc_subset_Icc_self ht)) _

lemma total_pos (N : ℕ) : 0 < total N :=
  lt_of_lt_of_le (mul_pos zero_lt_one (pow_pos (base_pos zero_lt_one le_rfl) _))
    (total_lower zero_lt_one le_rfl N)

lemma kernel_nn (N : ℕ) {t : ℝ} (h : t ∈ Icc (-3 : ℝ) 3) : 0 ≤ kernel N t :=
  mul_nonneg (inv_nonneg.mpr (total_pos N).le) (pow_nonneg (base_nn h) _)

lemma kernel_unit (N : ℕ) : (∫ t in (-3 : ℝ)..3, kernel N t) = 1 := by
  unfold kernel
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (total_pos N).ne'

lemma kernel_tail {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) (N : ℕ)
    {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (ht' : δ ≤ |t|) :
    kernel N t ≤ (ratio δ)^N / δ := by
  have hd := base_pos hδ h
  rw [kernel,inv_mul_eq_div,ratio,div_pow, div_div]
  exact div_le_div₀ (pow_nonneg (base_nn ⟨by linarith,by linarith⟩) _)
    (pow_le_pow_left₀ (base_nn ht) (base_anti (by rwa [abs_of_pos hδ])) _) (by positivity)
    (by rw [mul_comm]; exact total_lower hδ h N)

lemma kernel_poly (N : ℕ) :
    ∃ P : Poly, P.natDegree ≤ 2*N ∧ val P = kernel N := by
  let p : Poly := 1 - Polynomial.C (1/9 : ℝ)*X^2
  have hp : p.natDegree ≤ 2 := (natDegree_sub_le _ _).trans
    (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  refine ⟨Polynomial.C (total N)⁻¹ * p^N, natDegree_mul_le.trans ?_, ?_⟩
  · rw [natDegree_C, zero_add,natDegree_pow,mul_comm]
    gcongr
  ext t
  simp only [p, val, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, kernel, base]
  ring

lemma kernel_estimate {g : Fn} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) {x c : ℝ}
    (far : ∀ t ∈ Icc (-3 : ℝ) 3, |g (x-t) - c| ≤ M)
    (near : ∀ t, |t| ≤ δ → |g (x-t) - c| ≤ E) (N : ℕ) :
    |slide (kernel N) g x - c| ≤ E + (6*M/δ) * ratio δ ^ N := by
  let B := (ratio δ)^N / δ * M
  have hb : 0 ≤ B := mul_nonneg (div_nonneg (pow_nonneg (ratio_mem hδ h).1 _) hδ.le) hM
  have hw := kernel_cont N
  have hwc := (hw.mul (continuous_const (y := c))).intervalIntegrable (-3) 3 (μ := volume)
  have e : (∫ t in (-3:ℝ)..3, kernel N t * c) = c := by
    rw [intervalIntegral.integral_mul_const, kernel_unit, one_mul]
  rw [slide, ← e, ← intervalIntegral.integral_sub
    (f := fun t => kernel N t * g (x-t)) (g := fun t => kernel N t * c)
    ((hw.mul (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _) hwc]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  calc
    _ ≤ ∫ t in (-3:ℝ)..3, kernel N t * E + B := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((hw.mul (hg.comp (continuous_const.sub continuous_id))).sub
          (hw.mul continuous_const)).abs.intervalIntegrable _ _)
        ((hw.mul continuous_const |>.add continuous_const).intervalIntegrable _ _)
      intro t ht
      change |kernel N t * g (x-t) - kernel N t * c| ≤ kernel N t * E + B
      rw [← mul_sub, abs_mul, abs_of_nonneg (kernel_nn N ht)]
      rcases le_total |t| δ with ht' | ht'
      · exact (mul_le_mul_of_nonneg_left (near t ht') (kernel_nn N ht)).trans
          (le_add_of_nonneg_right hb)
      exact (mul_le_mul (kernel_tail hδ h N ht ht') (far t ht) (abs_nonneg _)
        ((kernel_nn N ht).trans (kernel_tail hδ h N ht ht'))).trans
        (le_add_of_nonneg_left (mul_nonneg (kernel_nn N ht) hE))
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun t => kernel N t * E)
        (g := fun _ => B) ((hw.mul continuous_const).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_mul_const, kernel_unit,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold B
      ring

end KLPS
