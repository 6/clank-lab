import PathLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Appendices A–B.

This module formalizes planar disk averages `P_r` on `ℂ` and proves:
1. Basic properties of `diskAvg r f x` (normalization, `[0, 1]`-preservation, monotonicity,
   linearity, simplex sum preservation, measurability).
2. The symmetric-difference boundary estimate `|P_R f (x + v) - P_R f x| ≤ 4 M ‖v‖ / R`.
3. The iterated disk comparison `|P_s (P_r f) x - P_s f x| ≤ 4 r / s` via Fubini.
4. The concavity / Jensen comparison for `rampL ε`:
   `P_R (l_ε ∘ P_r f) x - 4 s / R - 4 r / (ε s) ≤ P_R (l_ε ∘ P_s f) x` (line 637 & Eq. (11)).
5. Lebesgue differentiation of `diskAvg r` and existence of the first exceptional dyadic
   scale `s = H⁻¹ 2⁻ʲ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace Graham.DiskAvg

open Graham.PathLimit

/-- Planar disk average `(P_r f)(x) = (π r²)⁻¹ ∫_{y ∈ ball 0 r} f(x + y) dy` on `ℂ`. -/
def diskAvg (r : ℝ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ y in ball (0 : ℂ) r, f (x + y)

theorem volume_ball_complex_toReal (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (MeasureTheory.volume (ball a r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

theorem volume_ball_complex_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem diskAvg_eq_integral_ball_center (r : ℝ) (f : ℂ → ℝ) (x : ℂ) :
    diskAvg r f x = (Real.pi * r ^ 2)⁻¹ * ∫ y in ball x r, f y := by
  unfold diskAvg
  congr 1
  have hpre : (fun y : ℂ => x + y) ⁻¹' ball x r = ball (0 : ℂ) r := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hind : (fun y : ℂ => (ball (0 : ℂ) r).indicator (fun z => f (x + z)) y) =
      fun y => (ball x r).indicator f (x + y) := by
    ext y
    by_cases hy : y ∈ ball (0 : ℂ) r
    · have hy' : x + y ∈ ball x r := by rw [← hpre] at hy; exact hy
      simp [hy, hy']
    · have hy' : x + y ∉ ball x r := by rw [← hpre] at hy; exact hy
      simp [hy, hy']
  rw [hind]
  exact MeasureTheory.integral_add_left_eq_self ((ball x r).indicator f) x

theorem diskAvg_eq_setAverage_ball {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) (x : ℂ) :
    diskAvg r f x = ⨍ y in ball x r, f y ∂volume := by
  rw [diskAvg_eq_integral_ball_center, setAverage_eq, smul_eq_mul,
    Measure.real_def, volume_ball_complex_toReal x hr]

theorem diskAvg_eq_setAverage_closedBall {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) (x : ℂ) :
    diskAvg r f x = ⨍ y in closedBall x r, f y ∂volume := by
  rw [diskAvg_eq_setAverage_ball hr]
  have hdiff : volume (closedBall x r \ ball x r) = 0 := by
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      (measure_ball_lt_top.ne), Complex.volume_closedBall, Complex.volume_ball, tsub_self]
  have hae : (ball x r : Set ℂ) =ᵐ[volume] closedBall x r :=
    ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr ball_subset_closedBall).subset (by simp), hdiff⟩
  rw [setAverage_eq, setAverage_eq, setIntegral_congr_set hae, Measure.real_def, Measure.real_def,
    Complex.volume_closedBall, Complex.volume_ball]

lemma integrableOn_ball_of_bounded {f : ℂ → ℝ} {M : ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) (a : ℂ) (r : ℝ) :
    IntegrableOn f (ball a r) volume := by
  have : IsFiniteMeasure (volume.restrict (ball a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := M) ?_
  filter_upwards with z using by simpa [Real.norm_eq_abs] using hb z

theorem diskAvg_const {r : ℝ} (hr : 0 < r) (c : ℝ) (x : ℂ) :
    diskAvg r (fun _ => c) x = c := by
  rw [diskAvg_eq_setAverage_ball hr]
  have hne0 : volume (ball x r) ≠ 0 := by
    rw [volume_ball_complex_eq_ofReal x hr]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact setAverage_const hne0 measure_ball_lt_top.ne c

theorem diskAvg_mono {r : ℝ} (hr : 0 < r) {f g : ℂ → ℝ} {M : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ z, |f z| ≤ M) (hgb : ∀ z, |g z| ≤ M)
    (hle : ∀ z, f z ≤ g z) (x : ℂ) :
    diskAvg r f x ≤ diskAvg r g x := by
  rw [diskAvg_eq_integral_ball_center, diskAvg_eq_integral_ball_center]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono (integrableOn_ball_of_bounded hf hfb x r)
    (integrableOn_ball_of_bounded hg hgb x r) hle

theorem diskAvg_nonneg {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (x : ℂ) :
    0 ≤ diskAvg r f x := by
  rw [diskAvg_eq_integral_ball_center]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun y _ => hf y)

theorem diskAvg_le_const {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {M : ℝ}
    (hf : Measurable f) (hfb : ∀ z, |f z| ≤ M) (hle : ∀ z, f z ≤ M) (x : ℂ) :
    diskAvg r f x ≤ M := by
  calc diskAvg r f x
      ≤ diskAvg r (fun _ => M) x :=
        diskAvg_mono hr hf measurable_const hfb (fun _ => by
          rw [abs_of_nonneg (le_trans (abs_nonneg (f 0)) (hfb 0))]) hle x
    _ = M := diskAvg_const hr M x

theorem abs_diskAvg_le {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {M : ℝ}
    (hf : Measurable f) (hfb : ∀ z, |f z| ≤ M) (x : ℂ) :
    |diskAvg r f x| ≤ M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hfb 0)
  rw [diskAvg_eq_integral_ball_center, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi * r ^ 2)⁻¹)]
  have h1 : |∫ y in ball x r, f y| ≤ M * (volume (ball x r)).toReal := by
    calc |∫ y in ball x r, f y|
        = ‖∫ y in ball x r, f y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in ball x r, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball x r, M :=
          setIntegral_mono (integrableOn_ball_of_bounded hf hfb x r).norm
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            (fun y => by simpa [Real.norm_eq_abs] using hfb y)
      _ = M * (volume (ball x r)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  rw [volume_ball_complex_toReal x hr] at h1
  calc (Real.pi * r ^ 2)⁻¹ * |∫ y in ball x r, f y|
      ≤ (Real.pi * r ^ 2)⁻¹ * (M * (Real.pi * r ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M := by field_simp [Real.pi_ne_zero, hr.ne']

theorem diskAvg_mem_Icc {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : Measurable f) (hmem : ∀ z, f z ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    diskAvg r f x ∈ Icc (0 : ℝ) 1 := by
  have hfb : ∀ z, |f z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [(hmem z).1], (hmem z).2⟩
  exact ⟨diskAvg_nonneg hr (fun z => (hmem z).1) x,
         diskAvg_le_const hr hf hfb (fun z => (hmem z).2) x⟩

theorem diskAvg_const_mul (r c : ℝ) (f : ℂ → ℝ) (x : ℂ) :
    diskAvg r (fun z => c * f z) x = c * diskAvg r f x := by
  unfold diskAvg
  rw [integral_const_mul]
  ring

theorem diskAvg_finsetSum {ι : Type*} (s : Finset ι) {r : ℝ} {f : ι → ℂ → ℝ} {M : ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) (hb : ∀ i ∈ s, ∀ z, |f i z| ≤ M) (x : ℂ) :
    diskAvg r (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, diskAvg r (f i) x := by
  simp only [diskAvg_eq_integral_ball_center]
  rw [integral_finsetSum s (fun i hi => integrableOn_ball_of_bounded (hf i hi) (hb i hi) x r),
    Finset.mul_sum]

theorem diskAvg_measurable {r : ℝ} {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (diskAvg r f) := by
  unfold diskAvg
  refine measurable_const.mul ?_
  exact (StronglyMeasurable.integral_prod_right'
    (f := fun p : ℂ × ℂ => f (p.1 + p.2))
    (hf.comp measurable_add).stronglyMeasurable).measurable

/-! ### 2. Symmetric-difference boundary estimate -/

/--
`|P_R f(x + v) - P_R f(x)| ≤ 4 M ‖v‖ / R` for measurable `f` with `|f| ≤ M`. -/
theorem diskAvg_translate_sub_le {R M : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x v : ℂ) :
    |diskAvg R f (x + v) - diskAvg R f x| ≤ 4 * M * (‖v‖ / R) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hb 0)
  by_cases hv : R ≤ ‖v‖
  · have h1 := abs_diskAvg_le hR hf hb (x + v)
    have h2 := abs_diskAvg_le hR hf hb x
    have htri : |diskAvg R f (x + v) - diskAvg R f x| ≤ 2 * M := by
      have := abs_sub (diskAvg R f (x + v)) (diskAvg R f x)
      linarith
    have hge1 : 1 ≤ ‖v‖ / R := (one_le_div hR).mpr hv
    nlinarith
  push Not at hv
  have hRm : 0 < R - ‖v‖ := by linarith
  -- Express both integrals on `ball (x + v) R` and `ball x R`.
  rw [diskAvg_eq_integral_ball_center, diskAvg_eq_integral_ball_center, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi * R ^ 2)⁻¹)]
  let A : Set ℂ := ball (x + v) R
  let B : Set ℂ := ball x R
  have hintA : IntegrableOn f A volume := integrableOn_ball_of_bounded hf hb (x + v) R
  have hintB : IntegrableOn f B volume := integrableOn_ball_of_bounded hf hb x R
  have hintAB : IntegrableOn f (A ∩ B) volume := hintA.mono_set inter_subset_left
  have hintAdiff : IntegrableOn f (A \ B) volume := hintA.mono_set sdiff_subset
  have hintBdiff : IntegrableOn f (B \ A) volume := hintB.mono_set sdiff_subset
  have hsplitA : ∫ y in A, f y = (∫ y in A ∩ B, f y) + ∫ y in A \ B, f y := by
    have hdisj : Disjoint (A ∩ B) (A \ B) :=
      Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
    rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      hintAB hintAdiff, inter_union_sdiff]
  have hsplitB : ∫ y in B, f y = (∫ y in A ∩ B, f y) + ∫ y in B \ A, f y := by
    have hdisj : Disjoint (A ∩ B) (B \ A) := by
      rw [Set.disjoint_left]; intro z h1 h2; exact h2.2 h1.1
    have hunion : (A ∩ B) ∪ (B \ A) = B := by
      rw [inter_comm, inter_union_sdiff]
    rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      hintAB hintBdiff, hunion]
  have hsub_eq : (∫ y in A, f y) - ∫ y in B, f y =
      (∫ y in A \ B, f y) - ∫ y in B \ A, f y := by
    rw [hsplitA, hsplitB]; ring
  -- Measure of `B \ A`: contained in `ball x R \ ball x (R - ‖v‖)`.
  have hinner_sub : ball x (R - ‖v‖) ⊆ A := by
    intro y hy
    simp only [A, mem_ball, dist_eq_norm] at hy ⊢
    have : y - (x + v) = (y - x) - v := by ring
    rw [this]
    calc ‖(y - x) - v‖ ≤ ‖y - x‖ + ‖v‖ := norm_sub_le _ _
      _ < (R - ‖v‖) + ‖v‖ := by linarith
      _ = R := by ring
  have hBdiff_sub : B \ A ⊆ ball x R \ ball x (R - ‖v‖) :=
    sdiff_subset_sdiff_right hinner_sub
  have hvol_Bdiff : volume (B \ A) ≤ ENNReal.ofReal (2 * Real.pi * R * ‖v‖) := by
    calc volume (B \ A)
        ≤ volume (ball x R \ ball x (R - ‖v‖)) := measure_mono hBdiff_sub
      _ = volume (ball x R) - volume (ball x (R - ‖v‖)) :=
          measure_sdiff (ball_subset_ball (by linarith [norm_nonneg v])) measurableSet_ball.nullMeasurableSet
            measure_ball_lt_top.ne
      _ = ENNReal.ofReal (Real.pi * R ^ 2) - ENNReal.ofReal (Real.pi * (R - ‖v‖) ^ 2) := by
          rw [volume_ball_complex_eq_ofReal x hR, volume_ball_complex_eq_ofReal x hRm]
      _ = ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * (R - ‖v‖) ^ 2) :=
          (ENNReal.ofReal_sub _ (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Real.pi * R * ‖v‖) := by
          apply ENNReal.ofReal_le_ofReal
          have : Real.pi * R ^ 2 - Real.pi * (R - ‖v‖) ^ 2 =
              2 * Real.pi * R * ‖v‖ - Real.pi * ‖v‖ ^ 2 := by ring
          nlinarith [Real.pi_pos, sq_nonneg ‖v‖]
  -- By symmetry, `A \ B` has the exact same bound: `ball (x + v) (R - ‖v‖) ⊆ B`.
  have hinner_sub' : ball (x + v) (R - ‖v‖) ⊆ B := by
    intro y hy
    simp only [B, mem_ball, dist_eq_norm] at hy ⊢
    have : y - x = (y - (x + v)) + v := by ring
    rw [this]
    calc ‖(y - (x + v)) + v‖ ≤ ‖y - (x + v)‖ + ‖v‖ := norm_add_le _ _
      _ < (R - ‖v‖) + ‖v‖ := by linarith
      _ = R := by ring
  have hvol_Adiff : volume (A \ B) ≤ ENNReal.ofReal (2 * Real.pi * R * ‖v‖) := by
    calc volume (A \ B)
        ≤ volume (ball (x + v) R \ ball (x + v) (R - ‖v‖)) :=
          measure_mono (sdiff_subset_sdiff_right hinner_sub')
      _ = volume (ball (x + v) R) - volume (ball (x + v) (R - ‖v‖)) :=
          measure_sdiff (ball_subset_ball (by linarith [norm_nonneg v])) measurableSet_ball.nullMeasurableSet
            measure_ball_lt_top.ne
      _ = ENNReal.ofReal (Real.pi * R ^ 2) - ENNReal.ofReal (Real.pi * (R - ‖v‖) ^ 2) := by
          rw [volume_ball_complex_eq_ofReal (x + v) hR, volume_ball_complex_eq_ofReal (x + v) hRm]
      _ = ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * (R - ‖v‖) ^ 2) :=
          (ENNReal.ofReal_sub _ (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Real.pi * R * ‖v‖) := by
          apply ENNReal.ofReal_le_ofReal
          have : Real.pi * R ^ 2 - Real.pi * (R - ‖v‖) ^ 2 =
              2 * Real.pi * R * ‖v‖ - Real.pi * ‖v‖ ^ 2 := by ring
          nlinarith [Real.pi_pos, sq_nonneg ‖v‖]
  have hbound_set : ∀ (S : Set ℂ), volume S ≤ ENNReal.ofReal (2 * Real.pi * R * ‖v‖) →
      IntegrableOn f S volume → |∫ y in S, f y| ≤ M * (2 * Real.pi * R * ‖v‖) := by
    intro S hvol hintS
    have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
    calc |∫ y in S, f y|
        = ‖∫ y in S, f y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in S, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, M := setIntegral_mono hintS.norm (integrableOn_const (by simp [hfin]))
            (fun y => by simpa [Real.norm_eq_abs] using hb y)
      _ = M * (volume S).toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ M * (2 * Real.pi * R * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * R * ‖v‖)]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hA_bd := hbound_set (A \ B) hvol_Adiff hintAdiff
  have hB_bd := hbound_set (B \ A) hvol_Bdiff hintBdiff
  have hdiff_bd : |(∫ y in A, f y) - ∫ y in B, f y| ≤ 4 * M * Real.pi * R * ‖v‖ := by
    rw [hsub_eq]
    have := abs_sub (∫ y in A \ B, f y) (∫ y in B \ A, f y)
    linarith
  calc (Real.pi * R ^ 2)⁻¹ * |(∫ y in A, f y) - ∫ y in B, f y|
      ≤ (Real.pi * R ^ 2)⁻¹ * (4 * M * Real.pi * R * ‖v‖) :=
        mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
    _ = 4 * M * (‖v‖ / R) := by field_simp [Real.pi_ne_zero, hR.ne']

/-! ### 3. Iterated disk comparison (Fubini) and concavity comparison for `rampL` -/

/-- Fubini swap for iterated disk averages: `P_s (P_r f) = P_r (P_s f)` for bounded measurable `f`. -/
theorem diskAvg_comm {r s M : ℝ} {f : ℂ → ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x : ℂ) :
    diskAvg s (diskAvg r f) x = diskAvg r (diskAvg s f) x := by
  unfold diskAvg
  simp only [integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, mul_comm (Real.pi * s ^ 2)⁻¹ (Real.pi * r ^ 2)⁻¹]
  congr 1
  have hint : Integrable (Function.uncurry fun y w : ℂ => f (x + y + w))
      ((volume.restrict (ball (0 : ℂ) s)).prod (volume.restrict (ball (0 : ℂ) r))) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine ⟨(hf.comp ((measurable_const.add measurable_fst).add measurable_snd)).aestronglyMeasurable, ?_⟩
    refine HasFiniteIntegral.of_bounded (C := M) ?_
    filter_upwards with p using by simpa [Function.uncurry, Real.norm_eq_abs] using hb (x + p.1 + p.2)
  have hswap := MeasureTheory.integral_integral_swap hint
  calc ∫ y in ball (0 : ℂ) s, ∫ w in ball (0 : ℂ) r, f (x + y + w)
      = ∫ w in ball (0 : ℂ) r, ∫ y in ball (0 : ℂ) s, f (x + y + w) := hswap
    _ = ∫ w in ball (0 : ℂ) r, ∫ y in ball (0 : ℂ) s, f (x + w + y) := by
        congr 1; ext w; congr 1; ext y; congr 1; ring

/-- iterated disk comparison `|P_s (P_r f) x - P_s f x| ≤ 4 M r / s`. -/
theorem diskAvg_comp_sub_le {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) {f : ℂ → ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x : ℂ) :
    |diskAvg s (diskAvg r f) x - diskAvg s f x| ≤ 4 * M * (r / s) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hb 0)
  rw [diskAvg_comm hf hb x]
  have hconst : diskAvg r (fun _ => diskAvg s f x) x = diskAvg s f x := diskAvg_const hr _ x
  have hsub_eq : diskAvg r (diskAvg s f) x - diskAvg s f x =
      (Real.pi * r ^ 2)⁻¹ * ∫ y in ball (0 : ℂ) r, (diskAvg s f (x + y) - diskAvg s f x) := by
    conv_lhs => rw [← hconst]
    unfold diskAvg
    rw [← mul_sub, ← integral_sub]
    · exact integrableOn_ball_of_bounded
        ((diskAvg_measurable hf).comp (measurable_const.add measurable_id))
        (fun y => abs_diskAvg_le hs hf hb (x + y)) 0 r
    · exact integrableOn_const (hs := measure_ball_lt_top.ne)
  rw [hsub_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi * r ^ 2)⁻¹)]
  have hint1 : IntegrableOn (fun y => diskAvg s f (x + y)) (ball (0 : ℂ) r) volume :=
    integrableOn_ball_of_bounded
      ((diskAvg_measurable hf).comp (measurable_const.add measurable_id))
      (fun y => abs_diskAvg_le hs hf hb (x + y)) 0 r
  have hint2 : IntegrableOn (fun _ : ℂ => diskAvg s f x) (ball (0 : ℂ) r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hpt : ∀ y ∈ ball (0 : ℂ) r,
      ‖diskAvg s f (x + y) - diskAvg s f x‖ ≤ 4 * M * (r / s) := by
    intro y hy
    rw [Real.norm_eq_abs]
    calc |diskAvg s f (x + y) - diskAvg s f x|
        ≤ 4 * M * (‖y‖ / s) := diskAvg_translate_sub_le hs hf hb x y
      _ ≤ 4 * M * (r / s) := by
          have hyr : ‖y‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
          gcongr
  have hint_le : |∫ y in ball (0 : ℂ) r, (diskAvg s f (x + y) - diskAvg s f x)| ≤
      (4 * M * (r / s)) * (Real.pi * r ^ 2) := by
    calc |∫ y in ball (0 : ℂ) r, (diskAvg s f (x + y) - diskAvg s f x)|
        = ‖∫ y in ball (0 : ℂ) r, (diskAvg s f (x + y) - diskAvg s f x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in ball (0 : ℂ) r, ‖diskAvg s f (x + y) - diskAvg s f x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball (0 : ℂ) r, (4 * M * (r / s)) :=
          setIntegral_mono_on (hint1.sub hint2).norm
            (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hpt
      _ = (4 * M * (r / s)) * (Real.pi * r ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            volume_ball_complex_toReal 0 hr]
  calc (Real.pi * r ^ 2)⁻¹ * |∫ y in ball (0 : ℂ) r, (diskAvg s f (x + y) - diskAvg s f x)|
      ≤ (Real.pi * r ^ 2)⁻¹ * ((4 * M * (r / s)) * (Real.pi * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 4 * M * (r / s) := by field_simp [Real.pi_ne_zero, hr.ne']

/-- Elementary Jensen inequality for the concave ramp `rampL ε`:
`P_s (l_ε ∘ g) x ≤ l_ε (P_s g x)` for measurable `g : ℂ → [0, 1]`. -/
theorem diskAvg_rampL_le {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {g : ℂ → ℝ}
    (hg : Measurable g) (hmem : ∀ z, g z ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    diskAvg s (fun z => rampL ε (g z)) x ≤ rampL ε (diskAvg s g x) := by
  have hg_nn : ∀ z, 0 ≤ g z := fun z => (hmem z).1
  have hgb : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [(hmem z).1], (hmem z).2⟩
  have hrm : Measurable (fun z => rampL ε (g z)) :=
    (clamp_continuous.measurable.comp (hg.div_const ε))
  have hrb : ∀ z, |rampL ε (g z)| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(rampL_mem_Icc ε (g z)).1], (rampL_mem_Icc ε (g z)).2⟩
  rw [rampL_eq_min hε (diskAvg_nonneg hs hg_nn x)]
  refine le_min ?_ ?_
  · exact diskAvg_le_const hs hrm hrb (fun z => (rampL_mem_Icc ε (g z)).2) x
  · calc diskAvg s (fun z => rampL ε (g z)) x
        ≤ diskAvg s (fun z => ε⁻¹ * g z) x := by
          refine diskAvg_mono hs hrm (measurable_const.mul hg)
            (M := max 1 ε⁻¹)
            (fun z => (hrb z).trans (le_max_left _ _))
            (fun z => by
              change |ε⁻¹ * g z| ≤ max 1 ε⁻¹
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le)]
              calc ε⁻¹ * |g z| ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left (hgb z) (by positivity)
                _ = ε⁻¹ := mul_one _
                _ ≤ max 1 ε⁻¹ := le_max_right _ _)
            (fun z => by
              rw [rampL_eq_min hε (hg_nn z), div_eq_inv_mul]
              exact min_le_right _ _) x
      _ = ε⁻¹ * diskAvg s g x := diskAvg_const_mul s ε⁻¹ g x
      _ = diskAvg s g x / ε := by rw [div_eq_inv_mul]

/-- Lipschitz bound for `rampL ε`: `|rampL ε a - rampL ε b| ≤ |a - b| / ε`. -/
theorem abs_rampL_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |rampL ε a - rampL ε b| ≤ |a - b| / ε := by
  have hclamp : ∀ u v : ℝ, |clamp u - clamp v| ≤ |u - v| := by
    intro u v
    unfold clamp
    simp only [max_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  unfold rampL
  calc |clamp (a / ε) - clamp (b / ε)|
      ≤ |a / ε - b / ε| := hclamp _ _
    _ = |a - b| / ε := by rw [← sub_div, abs_div, abs_of_pos hε]

/-- Eq. (11):
`P_R (l_ε ∘ P_r f) x - 4 s / R - 4 r / (ε s) ≤ P_R (l_ε ∘ P_s f) x`
for any `0 < r, s, R, ε` and measurable `f : ℂ → [0, 1]`. -/
theorem diskAvg_rampL_scale_comparison {r s R ε : ℝ} (hr : 0 < r) (hs : 0 < s) (hR : 0 < R)
    (hε : 0 < ε) {f : ℂ → ℝ} (hf : Measurable f) (hmem : ∀ z, f z ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    diskAvg R (fun z => rampL ε (diskAvg r f z)) x - 4 * (s / R) - 4 * (r / (ε * s)) ≤
      diskAvg R (fun z => rampL ε (diskAvg s f z)) x := by
  have hfb : ∀ z, |f z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [(hmem z).1], (hmem z).2⟩
  have hlr_meas : Measurable (fun z => rampL ε (diskAvg r f z)) :=
    clamp_continuous.measurable.comp ((diskAvg_measurable hf).div_const ε)
  have hlr_bd : ∀ z, |rampL ε (diskAvg r f z)| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(rampL_mem_Icc ε (diskAvg r f z)).1], (rampL_mem_Icc ε (diskAvg r f z)).2⟩
  have hls_meas : Measurable (fun z => rampL ε (diskAvg s f z)) :=
    clamp_continuous.measurable.comp ((diskAvg_measurable hf).div_const ε)
  have hls_bd : ∀ z, |rampL ε (diskAvg s f z)| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(rampL_mem_Icc ε (diskAvg s f z)).1], (rampL_mem_Icc ε (diskAvg s f z)).2⟩
  -- Step 1: `|P_R (P_s (l_ε ∘ P_r f)) - P_R (l_ε ∘ P_r f)| ≤ 4 s / R`.
  have hstep1 := diskAvg_comp_sub_le hs hR hlr_meas hlr_bd x
  rw [mul_one] at hstep1
  -- Step 2: Pointwise `P_s (l_ε ∘ P_r f) z ≤ l_ε (P_s (P_r f) z) ≤ l_ε (P_s f z) + 4 r / (ε s)`.
  have hstep2 : ∀ z, diskAvg s (fun w => rampL ε (diskAvg r f w)) z ≤
      rampL ε (diskAvg s f z) + 4 * (r / (ε * s)) := by
    intro z
    have hj := diskAvg_rampL_le hs hε (diskAvg_measurable hf) (diskAvg_mem_Icc hr hf hmem) z
    have hcomp := diskAvg_comp_sub_le hr hs hf hfb z
    rw [mul_one] at hcomp
    have hlip := abs_rampL_sub_le hε (diskAvg s (diskAvg r f) z) (diskAvg s f z)
    have hdiff : rampL ε (diskAvg s (diskAvg r f) z) - rampL ε (diskAvg s f z) ≤
        4 * (r / (ε * s)) := by
      calc rampL ε (diskAvg s (diskAvg r f) z) - rampL ε (diskAvg s f z)
          ≤ |rampL ε (diskAvg s (diskAvg r f) z) - rampL ε (diskAvg s f z)| := le_abs_self _
        _ ≤ |diskAvg s (diskAvg r f) z - diskAvg s f z| / ε := hlip
        _ ≤ (4 * (r / s)) / ε := div_le_div_of_nonneg_right hcomp hε.le
        _ = 4 * (r / (ε * s)) := by field_simp [hε.ne', hs.ne']
    linarith
  -- Step 3: Average Step 2 over `ball x R`.
  have hstep3 : diskAvg R (diskAvg s (fun w => rampL ε (diskAvg r f w))) x ≤
      diskAvg R (fun z => rampL ε (diskAvg s f z)) x + 4 * (r / (ε * s)) := by
    have hC : 0 ≤ 4 * (r / (ε * s)) := by positivity
    have hmon := diskAvg_mono hR (diskAvg_measurable hlr_meas)
      (g := fun z => rampL ε (diskAvg s f z) + 4 * (r / (ε * s)))
      (hls_meas.add measurable_const) (M := 1 + 4 * (r / (ε * s)))
      (fun z => (abs_diskAvg_le hs hlr_meas hlr_bd z).trans (by linarith))
      (fun z => by
        have := abs_add_le (rampL ε (diskAvg s f z)) (4 * (r / (ε * s)))
        rw [abs_of_nonneg hC] at this
        linarith [hls_bd z])
      hstep2 x
    have hadd : diskAvg R (fun z => rampL ε (diskAvg s f z) + 4 * (r / (ε * s))) x =
        diskAvg R (fun z => rampL ε (diskAvg s f z)) x + 4 * (r / (ε * s)) := by
      have hconst := diskAvg_const hR (4 * (r / (ε * s))) x
      conv_rhs => rw [← hconst]
      unfold diskAvg
      rw [← mul_add, ← integral_add]
      · exact integrableOn_ball_of_bounded
          (hls_meas.comp (measurable_const.add measurable_id)) (fun z => hls_bd (x + z)) 0 R
      · exact integrableOn_const (hs := measure_ball_lt_top.ne)
    rw [hadd] at hmon
    exact hmon
  have h1_lo : diskAvg R (fun z => rampL ε (diskAvg r f z)) x - 4 * (s / R) ≤
      diskAvg R (diskAvg s (fun w => rampL ε (diskAvg r f w))) x := by
    have := (abs_le.mp hstep1).1
    linarith
  linarith

/-! ### 4. Lebesgue differentiation and existence of the first exceptional dyadic scale -/

/-- Colour indicator `1_{c z = k}` as a real function on `ℂ`. -/
def colorInd (c : ℂ → Fin 3) (k : Fin 3) (z : ℂ) : ℝ :=
  if c z = k then 1 else 0

lemma colorInd_measurable {c : ℂ → Fin 3} (hc : Measurable c) (k : Fin 3) :
    Measurable (colorInd c k) := by
  unfold colorInd
  exact Measurable.ite (hc (measurableSet_singleton k)) measurable_const measurable_const

lemma colorInd_mem_Icc (c : ℂ → Fin 3) (k : Fin 3) (z : ℂ) :
    colorInd c k z ∈ Icc (0 : ℝ) 1 := by
  unfold colorInd
  split_ifs <;> norm_num

lemma colorInd_sum (c : ℂ → Fin 3) (z : ℂ) :
    ∑ k : Fin 3, colorInd c k z = 1 := by
  simp [colorInd]

/-- For a measurable 3-colouring `c`, `diskAvg (r j) (colorInd c k) → colorInd c k` a.e.
whenever `r j → 0+`. -/
theorem ae_tendsto_diskAvg_colorInd {c : ℂ → Fin 3} (hc : Measurable c) (k : Fin 3)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      Tendsto (fun j => diskAvg (r j) (colorInd c k) x) atTop (𝓝 (colorInd c k x)) := by
  have hloc : LocallyIntegrable (colorInd c k) (volume : Measure ℂ) := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    exact integrableOn_ball_of_bounded (colorInd_measurable hc k)
      (fun z => abs_le.mpr ⟨by linarith [(colorInd_mem_Icc c k z).1], (colorInd_mem_Icc c k z).2⟩) x 1
  have hr_nhds : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_lim
      (Eventually.of_forall hr_pos)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℂ)) hloc 1]
    with x hx
  have hspec := hx (fun _ => x) r hr_nhds
    (Eventually.of_forall fun j => mem_closedBall_self (by linarith [hr_pos j]))
  refine hspec.congr (fun j => (diskAvg_eq_setAverage_closedBall (hr_pos j) (colorInd c k) x).symm)

/-- for any measurable 3-colouring `c : ℂ → Fin 3`,
`H > 0`, `R > 0`, `δ > 0`, and `0 < η < 1/6`, along the dyadic scale list `s_j = H⁻¹ 2⁻ʲ`
there exists a **first** index `j : ℕ` for which some `H`-disk has bad proportion at least `η`. -/
theorem exists_first_exceptional_scale {c : ℂ → Fin 3} (hc : Measurable c)
    {H R δ η : ℝ} (hH : 0 < H) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : η < 1 / 6) :
    let s : ℕ → ℝ := fun j => H⁻¹ * ((1 : ℝ) / 2) ^ j
    let q : ℕ → Fin 3 → ℂ → ℝ := fun j k x =>
      diskAvg R (fun z => rampL δ (diskAvg (s j) (colorInd c k) z)) x
    let badProp : ℕ → ℂ → ℝ := fun j center =>
      (Real.pi * H ^ 2)⁻¹ *
        (volume (ball center H ∩ {x : ℂ | ∃ k : Fin 3, q j k x ≤ 2 / 5})).toReal
    ∃ j : ℕ, (∃ center : ℂ, η ≤ badProp j center) ∧
      ∀ j' < j, ∀ center : ℂ, badProp j' center < η := by
  intro s q badProp
  -- First show `∃ j, η ≤ badProp j 0`; then take the least `j` via `Nat.find`.
  have hex : ∃ j : ℕ, ∃ center : ℂ, η ≤ badProp j center := by
    suffices h0 : ∃ j : ℕ, η ≤ badProp j 0 by
      obtain ⟨j, hj⟩ := h0; exact ⟨j, 0, hj⟩
    have hs_pos : ∀ j, 0 < s j := fun j => by dsimp only [s]; positivity
    have hs_lim : Tendsto s atTop (𝓝 0) := by
      have hpow : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [s] using hpow.const_mul H⁻¹
    -- For each `k : Fin 3`, `rampL δ (diskAvg (s j) (colorInd c k) z) → colorInd c k z` a.e.
    have hq_ae : ∀ k : Fin 3, ∀ᵐ x ∂(volume : Measure ℂ),
        Tendsto (fun j => q j k x) atTop (𝓝 (diskAvg R (colorInd c k) x)) := by
      intro k
      have hae_inner : ∀ᵐ z ∂(volume : Measure ℂ),
          Tendsto (fun j => rampL δ (diskAvg (s j) (colorInd c k) z)) atTop
            (𝓝 (colorInd c k z)) := by
        filter_upwards [ae_tendsto_diskAvg_colorInd hc k hs_pos hs_lim] with z hz
        have hcont : Continuous (rampL δ) := clamp_continuous.comp (continuous_id.div_const δ)
        have hval : rampL δ (colorInd c k z) = colorInd c k z := by
          unfold colorInd
          split_ifs
          · rw [rampL_eq_min hδ (by norm_num : (0 : ℝ) ≤ 1)]
            exact min_eq_left ((one_le_div hδ).mpr hδ1)
          · rw [rampL_eq_min hδ le_rfl]; simp
        rw [← hval]
        exact hcont.continuousAt.tendsto.comp hz
      -- Apply DCT to `diskAvg R` at every `x : ℂ`!
      refine Eventually.of_forall fun x => ?_
      dsimp only [q, diskAvg]
      refine Tendsto.const_mul _ ?_
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun j => ((clamp_continuous.measurable.comp
          ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ)).comp
          (measurable_const.add measurable_id)).aestronglyMeasurable)
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (fun j => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          have hm := rampL_mem_Icc δ (diskAvg (s j) (colorInd c k) (x + y))
          unfold diskAvg at hm
          exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩) ?_
      -- Shift `hae_inner` by `x`.
      have hshift : ∀ᵐ y ∂(volume : Measure ℂ),
          Tendsto (fun j => rampL δ (diskAvg (s j) (colorInd c k) (x + y))) atTop
            (𝓝 (colorInd c k (x + y))) := by
        have hmp : MeasurePreserving (fun y : ℂ => x + y) volume volume :=
          measurePreserving_add_left volume x
        exact hmp.quasiMeasurePreserving.ae hae_inner
      exact ae_restrict_of_ae hshift
    -- Sum over `k : Fin 3` and average over `ball 0 H`: limit is `1`.
    have hsum_lim : Tendsto
        (fun j => (Real.pi * H ^ 2)⁻¹ * ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x)
        atTop (𝓝 1) := by
      have hlim_int : Tendsto
          (fun j => ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x)
          atTop (𝓝 (∫ x in ball (0 : ℂ) H, (1 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (3 : ℝ))
          (fun j => (Finset.measurable_sum _ fun k _ =>
            diskAvg_measurable (clamp_continuous.measurable.comp
              ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ))).aestronglyMeasurable)
          (integrableOn_const (hs := measure_ball_lt_top.ne))
          (fun j => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ =>
              diskAvg_nonneg hR (fun z => (rampL_mem_Icc δ _).1) x)]
            calc ∑ k : Fin 3, q j k x
                ≤ ∑ _k : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
                  (diskAvg_mem_Icc hR (clamp_continuous.measurable.comp
                    ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ))
                    (fun z => rampL_mem_Icc δ _) x).2
              _ = 3 := by norm_num) ?_
        have hall : ∀ᵐ x ∂(volume : Measure ℂ),
            ∀ k : Fin 3, Tendsto (fun j => q j k x) atTop (𝓝 (diskAvg R (colorInd c k) x)) :=
          ae_all_iff.mpr hq_ae
        refine ae_restrict_of_ae ?_
        filter_upwards [hall] with x hx
        have hsum1 : ∑ k : Fin 3, diskAvg R (colorInd c k) x = 1 := by
          rw [← diskAvg_finsetSum Finset.univ (M := 1)
            (fun k _ => colorInd_measurable hc k)
            (fun k _ z => abs_le.mpr ⟨by linarith [(colorInd_mem_Icc c k z).1], (colorInd_mem_Icc c k z).2⟩) x]
          simp only [colorInd_sum, diskAvg_const hR 1 x]
        rw [← hsum1]
        exact tendsto_finsetSum Finset.univ fun k _ => hx k
      have h1 : (Real.pi * H ^ 2)⁻¹ * ∫ _ in ball (0 : ℂ) H, (1 : ℝ) = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          volume_ball_complex_toReal 0 hH]
        field_simp [Real.pi_ne_zero, hH.ne']
      rw [← h1]
      exact hlim_int.const_mul _
    -- Compare with `(6/5) * (1 - η) > 1`.
    have hgt1 : 1 < (6 / 5 : ℝ) * (1 - η) := by linarith
    have hev : ∀ᶠ j in atTop,
        (Real.pi * H ^ 2)⁻¹ * ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x < (6 / 5) * (1 - η) :=
      hsum_lim.eventually (Iio_mem_nhds hgt1)
    obtain ⟨j, hj⟩ := hev.exists
    refine ⟨j, ?_⟩
    by_contra hlt
    push Not at hlt
    -- On `Good := ball 0 H \ Bad`, every `q j k x > 2/5`, so `∑ k, q j k x ≥ 6/5`.
    let Bad : Set ℂ := ball (0 : ℂ) H ∩ {x : ℂ | ∃ k : Fin 3, q j k x ≤ 2 / 5}
    let Good : Set ℂ := ball (0 : ℂ) H \ Bad
    have hBad_meas : MeasurableSet Bad := by
      refine measurableSet_ball.inter ?_
      have heq : {x : ℂ | ∃ k : Fin 3, q j k x ≤ 2 / 5} =
          ⋃ k : Fin 3, {x : ℂ | q j k x ≤ 2 / 5} := by ext x; simp
      rw [heq]
      refine MeasurableSet.iUnion fun k => measurableSet_le ?_ measurable_const
      exact diskAvg_measurable (clamp_continuous.measurable.comp
        ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ))
    have hGood_meas : MeasurableSet Good := measurableSet_ball.diff hBad_meas
    have hsum_ge : ∀ x ∈ Good, (6 / 5 : ℝ) ≤ ∑ k : Fin 3, q j k x := by
      intro x hx
      have hnot : ¬ ∃ k : Fin 3, q j k x ≤ 2 / 5 := fun h => hx.2 ⟨hx.1, h⟩
      push Not at hnot
      have h0 := hnot 0
      have h1 := hnot 1
      have h2 := hnot 2
      rw [Fin.sum_univ_three]
      linarith
    have hsum_nn : ∀ x, 0 ≤ ∑ k : Fin 3, q j k x := fun x =>
      Finset.sum_nonneg fun k _ => diskAvg_nonneg hR (fun z => (rampL_mem_Icc δ _).1) x
    have hint_sum : IntegrableOn (fun x => ∑ k : Fin 3, q j k x) (ball (0 : ℂ) H) volume := by
      refine integrableOn_ball_of_bounded (M := 3)
        (Finset.measurable_sum _ fun k _ => diskAvg_measurable (clamp_continuous.measurable.comp
          ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ)))
        (fun x => by
          change |∑ k : Fin 3, q j k x| ≤ 3
          rw [abs_of_nonneg (hsum_nn x)]
          calc ∑ k : Fin 3, q j k x
              ≤ ∑ _k : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
                (diskAvg_mem_Icc hR (clamp_continuous.measurable.comp
                  ((diskAvg_measurable (colorInd_measurable hc k)).div_const δ))
                  (fun z => rampL_mem_Icc δ _) x).2
            _ = 3 := by norm_num) 0 H
    have hint_lb : (6 / 5 : ℝ) * (volume Good).toReal ≤
        ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x := by
      calc (6 / 5 : ℝ) * (volume Good).toReal
          = ∫ _ in Good, (6 / 5 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ ∫ x in Good, ∑ k : Fin 3, q j k x :=
            setIntegral_mono_on (integrableOn_const (hs := by
              exact ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne))
              (hint_sum.mono_set sdiff_subset) hGood_meas hsum_ge
        _ ≤ ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x :=
            setIntegral_mono_set hint_sum (Eventually.of_forall hsum_nn)
              (Eventually.of_forall sdiff_subset)
    have hvol_Good : (volume Good).toReal = Real.pi * H ^ 2 - (volume Bad).toReal := by
      have hBad_fin : volume Bad ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
      rw [measure_sdiff inter_subset_left hBad_meas.nullMeasurableSet hBad_fin,
        ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) measure_ball_lt_top.ne,
        volume_ball_complex_toReal 0 hH]
    rw [hvol_Good] at hint_lb
    have hBad_lt : (volume Bad).toReal < η * (Real.pi * H ^ 2) := by
      have hpos : 0 < Real.pi * H ^ 2 := by positivity
      dsimp only [badProp] at hlt
      rwa [inv_mul_lt_iff₀ hpos, mul_comm] at hlt
    have hGood_gt : (1 - η) * (Real.pi * H ^ 2) < Real.pi * H ^ 2 - (volume Bad).toReal := by
      linarith
    have hpos : 0 < Real.pi * H ^ 2 := by positivity
    have hfinal : (6 / 5 : ℝ) * (1 - η) ≤
        (Real.pi * H ^ 2)⁻¹ * ∫ x in ball (0 : ℂ) H, ∑ k : Fin 3, q j k x := by
      rw [le_inv_mul_iff₀ hpos]
      nlinarith
    linarith
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j' hj' center => ?_⟩
  by_contra hge
  push Not at hge
  exact Nat.find_min hex hj' ⟨center, hge⟩

#print axioms diskAvg_translate_sub_le
#print axioms diskAvg_comp_sub_le
#print axioms diskAvg_rampL_le
#print axioms diskAvg_rampL_scale_comparison
#print axioms ae_tendsto_diskAvg_colorInd
#print axioms exists_first_exceptional_scale

end Graham.DiskAvg
