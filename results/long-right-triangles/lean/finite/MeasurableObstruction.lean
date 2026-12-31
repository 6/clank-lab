import DiskAvg
import Graham
import InitialScale
import MeasureBridge
import PathExperiment
import PathLimit
import Periodization
import TorusFourier
import TorusGapSelection
import TorusSmoothing

/-!
# Measurable Obstruction (`Graham.Inputs.measurable`)

Final assembly proving the measurability input `Graham.Inputs.measurable` over ℝ, conditional explicitly on
`Graham.ArcOverlap.ChristIliopoulouThm1_5` (Theorem 1.5 of Christ–Iliopoulou, kept as an explicit
`Prop` hypothesis here). `Graham.Pollard.arc_bound` supplies it in `Full.lean`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal

namespace Graham.MeasurableObstruction

open Graham.PathLimit (Phi Phi_continuous Phi_nonneg Phi_eq_zero_iff
  clamp clamp_mem_Icc clamp_continuous rampL rampG rampE
  rampL_mem_Icc rampG_mem_Icc rampE_mem_Icc
  Phi_ramp_ggl Phi_ramp_ell compact_zero_transfer
  exists_threshold_of_no_counterexample_seq)
open Graham.DiskAvg (diskAvg colorInd colorInd_measurable colorInd_mem_Icc
  diskAvg_mem_Icc diskAvg_measurable volume_ball_complex_toReal)
open Graham.Periodization (Phi_le_two measurable_Phi phi_colorInd_integral_eq_zero)
open Graham.MeasureBridge (regular_iff_measurable monoComplex mono_null_iff_complex_null)
open Graham.InitialScale (gK lK gK_mem_Icc lK_mem_Icc gK_continuous lK_continuous
  Phi_gK_gK_lK_eq_zero indRadius outerRadius pAvg qAvg hAvg InitialScaleSeq)
open Graham.PathExperiment (stageD stageRad stageA pStage qStage hWeight mWeight nWeight
  badSet PathStageSeq contradiction_of_stage_seq_family)
open Graham.TorusGapSelection (annulusEnergy exists_torus_gap_exponent
  annulusEnergy_comp_lipschitz_tendsto_zero periodize_comp_diskAvg_eq
  diskAvg_shift_L1_tendsto_zero_of_gap)

/-! ### 1. Translation invariance, Lipschitz/continuity helpers, and `Φ` transfer -/

/-- Translate a planar colouring `c : Colouring ℝ` by `x₀ : ℂ`. -/
def translateColouring (c : Graham.Colouring ℝ) (x₀ : ℂ) : Graham.Colouring ℝ :=
  fun p => c (p.1 + x₀.re, p.2 + x₀.im)

/-- View a planar colouring `c : Colouring ℝ` on `ℂ`. -/
def toComplexColouring (c : Graham.Colouring ℝ) : ℂ → Fin 3 :=
  fun z => c (z.re, z.im)

lemma measurable_translateColouring {c : Graham.Colouring ℝ} (hc : Measurable c) (x₀ : ℂ) :
    Measurable (translateColouring c x₀) :=
  hc.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))

lemma measurable_toComplexColouring {c : Graham.Colouring ℝ} (hc : Measurable c) :
    Measurable (toComplexColouring c) :=
  hc.comp Complex.measurableEquivRealProd.measurable

lemma toComplexColouring_translate (c : Graham.Colouring ℝ) (x₀ z : ℂ) :
    toComplexColouring (translateColouring c x₀) z = toComplexColouring c (z + x₀) := by
  simp [toComplexColouring, translateColouring]

lemma colorInd_translate (c : Graham.Colouring ℝ) (x₀ : ℂ) (col : Fin 3) (z : ℂ) :
    colorInd (toComplexColouring (translateColouring c x₀)) col z =
      colorInd (toComplexColouring c) col (z + x₀) := by
  simp [colorInd, toComplexColouring_translate]

lemma diskAvg_translate (r : ℝ) (f : ℂ → ℝ) (x₀ z : ℂ) :
    diskAvg r (fun w => f (w + x₀)) z = diskAvg r f (z + x₀) := by
  unfold diskAvg
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
  rw [add_right_comm]

lemma monoComplex_translate_null {H : ℝ} {c : Graham.Colouring ℝ}
    (hnull : MeasureTheory.volume (monoComplex H c) = 0) (x₀ : ℂ) :
    MeasureTheory.volume (monoComplex H (translateColouring c x₀)) = 0 := by
  let T : ℂ × ℝ → ℂ × ℝ := fun p => (p.1 + x₀, p.2)
  have hmp : MeasurePreserving T MeasureTheory.volume MeasureTheory.volume :=
    (measurePreserving_add_right (MeasureTheory.volume : Measure ℂ) x₀).prod
      (MeasurePreserving.id (MeasureTheory.volume : Measure ℝ))
  have hpre : monoComplex H (translateColouring c x₀) = T ⁻¹' monoComplex H c := by
    ext ⟨z, θ⟩
    simp only [monoComplex, translateColouring, mem_preimage, mem_ofPred_eq, T]
    have h0 : (z.re + x₀.re, z.im + x₀.im) = ((z + x₀).re, (z + x₀).im) := by
      ext <;> simp
    have h1 : ((z + Complex.exp (↑θ * Complex.I)).re + x₀.re,
        (z + Complex.exp (↑θ * Complex.I)).im + x₀.im) =
        ((z + x₀ + Complex.exp (↑θ * Complex.I)).re,
        (z + x₀ + Complex.exp (↑θ * Complex.I)).im) := by
      ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring
    have h2 : ((z + Complex.I * ↑H * Complex.exp (↑θ * Complex.I)).re + x₀.re,
        (z + Complex.I * ↑H * Complex.exp (↑θ * Complex.I)).im + x₀.im) =
        ((z + x₀ + Complex.I * ↑H * Complex.exp (↑θ * Complex.I)).re,
        (z + x₀ + Complex.I * ↑H * Complex.exp (↑θ * Complex.I)).im) := by
      ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring
    rw [h0, h1, h2]
  rw [hpre]
  have hemb : MeasurableEmbedding T :=
    (measurableEmbedding_addRight x₀).prodMap MeasurableEmbedding.id
  rw [hmp.measure_preimage_emb hemb, hnull]

lemma volume_bad_ball_translate (H R δ s : ℝ) (c : Graham.Colouring ℝ) (x₀ : ℂ) :
    MeasureTheory.volume
      (Metric.ball (0 : ℂ) H ∩
        {x : ℂ | ∃ col : Fin 3,
          diskAvg R (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring (translateColouring c x₀)) col) z)) x ≤ 2 / 5}) =
    MeasureTheory.volume
      (Metric.ball x₀ H ∩
        {x : ℂ | ∃ col : Fin 3,
          diskAvg R (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) z)) x ≤ 2 / 5}) := by
  let T : ℂ → ℂ := fun z => z + x₀
  have hmp : MeasurePreserving T MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_add_right (MeasureTheory.volume : Measure ℂ) x₀
  have hpre :
      (Metric.ball (0 : ℂ) H ∩
        {x : ℂ | ∃ col : Fin 3,
          diskAvg R (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring (translateColouring c x₀)) col) z)) x ≤ 2 / 5}) =
      T ⁻¹' (Metric.ball x₀ H ∩
        {x : ℂ | ∃ col : Fin 3,
          diskAvg R (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) z)) x ≤ 2 / 5}) := by
    ext x
    simp only [mem_inter_iff, mem_ball, mem_preimage, mem_ofPred_eq, T,
      dist_eq_norm, sub_zero, add_sub_cancel_right]
    constructor <;> rintro ⟨hx, col, hcol⟩ <;> refine ⟨hx, col, ?_⟩
    · have heq : (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring (translateColouring c x₀)) col) z)) =
          (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) (z + x₀))) := by
        ext z; rw [show colorInd (toComplexColouring (translateColouring c x₀)) col =
          fun w => colorInd (toComplexColouring c) col (w + x₀) from funext (colorInd_translate c x₀ col),
          diskAvg_translate]
      rw [heq] at hcol
      rwa [diskAvg_translate (f := fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) z))] at hcol
    · have heq : (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring (translateColouring c x₀)) col) z)) =
          (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) (z + x₀))) := by
        ext z; rw [show colorInd (toComplexColouring (translateColouring c x₀)) col =
          fun w => colorInd (toComplexColouring c) col (w + x₀) from funext (colorInd_translate c x₀ col),
          diskAvg_translate]
      rw [heq, diskAvg_translate (f := fun z => rampL δ (diskAvg s (colorInd (toComplexColouring c) col) z))]
      exact hcol
  rw [hpre]
  exact hmp.measure_preimage_emb (measurableEmbedding_addRight x₀) _

lemma abs_clamp_sub_le (x y : ℝ) : |clamp x - clamp y| ≤ |x - y| := by
  unfold clamp
  have h1 : min 1 x ≤ min 1 y + |x - y| := by
    rcases le_total 1 y with hy | hy
    · rw [min_eq_left hy]; exact le_trans (min_le_left _ _) (by linarith [abs_nonneg (x - y)])
    · rw [min_eq_right hy]; exact le_trans (min_le_right _ _) (by linarith [(abs_le.mp (le_rfl : |x - y| ≤ |x - y|)).2])
  have h2 : min 1 y ≤ min 1 x + |x - y| := by
    rcases le_total 1 x with hx | hx
    · rw [min_eq_left hx]; exact le_trans (min_le_left _ _) (by linarith [abs_nonneg (x - y)])
    · rw [min_eq_right hx]
      have : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact (abs_le.mp (le_rfl : |y - x| ≤ |y - x|)).2
      exact le_trans (min_le_right _ _) (by linarith)
  rw [abs_le]
  constructor
  · have : max 0 (min 1 y) ≤ max 0 (min 1 x) + |x - y| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min 1 x), abs_nonneg (x - y)])
        (by linarith [le_max_right (0 : ℝ) (min 1 x)])
    linarith
  · have : max 0 (min 1 x) ≤ max 0 (min 1 y) + |x - y| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min 1 y), abs_nonneg (x - y)])
        (by linarith [le_max_right (0 : ℝ) (min 1 y)])
    linarith

lemma rampL_continuous (δ : ℝ) : Continuous (rampL δ) :=
  clamp_continuous.comp (continuous_id.div_const δ)

lemma rampG_continuous (δ : ℝ) : Continuous (rampG δ) :=
  clamp_continuous.comp ((continuous_id.sub continuous_const).div_const δ)

lemma rampE_continuous (δ : ℝ) : Continuous (rampE δ) :=
  clamp_continuous.comp ((continuous_id.sub continuous_const).div_const δ)

/-- Shrinking the inner ball radius `R₁ ≤ R₂` preserves vanishing of normalized `Φ`-averages. -/
lemma local_phi_shrink_ball {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    {H : ℕ → ℝ} (hH : ∀ n, 0 < H n)
    {f₁ f₂ f₃ : ℕ → ℂ → ℝ}
    (hf₁ : ∀ n, Measurable (f₁ n)) (hf₂ : ∀ n, Measurable (f₂ n)) (hf₃ : ∀ n, Measurable (f₃ n))
    (hm₁ : ∀ n z, f₁ n z ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ n z, f₂ n z ∈ Icc (0 : ℝ) 1)
    (hm₃ : ∀ n z, f₃ n z ∈ Icc (0 : ℝ) 1)
    (htend : Tendsto (fun n =>
      (1 / (Real.pi * (R₂ * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R₂ * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (Real.pi * (R₁ * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R₁ * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0) := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have hlim : Tendsto (fun n =>
      (R₂ / R₁) ^ 2 * ((1 / (Real.pi * (R₂ * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R₂ * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul ((R₂ / R₁) ^ 2)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · have hcoeff : 0 ≤ (1 / (Real.pi * (R₁ * H n) ^ 2)) * (1 / (2 * Real.pi)) := by positivity
    exact mul_nonneg hcoeff (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
      setIntegral_nonneg measurableSet_ball fun z _ =>
        Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)
  · have hHn := hH n
    have hsub : Metric.ball (0 : ℂ) (R₁ * H n) ⊆ Metric.ball (0 : ℂ) (R₂ * H n) :=
      Metric.ball_subset_ball (by nlinarith)
    have hint : ∀ θ : ℝ, IntegrableOn (fun z : ℂ =>
        Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
          (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        (Metric.ball (0 : ℂ) (R₂ * H n)) MeasureTheory.volume := fun θ => by
      have hm_z : Measurable (fun z : ℂ =>
          Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
            (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
        measurable_Phi (hf₁ n) ((hf₂ n).comp (measurable_id.add measurable_const))
          ((hf₃ n).comp (measurable_id.add measurable_const))
      have : IsFiniteMeasure ((MeasureTheory.volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (R₂ * H n))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ⟨hm_z.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)]
          exact Phi_le_two (hm₁ n z) (hm₂ n _) (hm₃ n _))⟩
    have hint_θ : ∀ (R : ℝ), 0 < R → IntegrableOn (fun θ : ℝ =>
        ∫ z in Metric.ball (0 : ℂ) (R * H n),
          Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
            (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        (Set.Ioo (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume := fun R hR => by
      have hm_joint : Measurable (fun p : ℝ × ℂ =>
          Phi (f₁ n p.2) (f₂ n (p.2 + Complex.exp (Complex.I * (p.1 : ℂ))))
            (f₃ n (p.2 + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))))) := by
        have hexp : Measurable (fun p : ℝ × ℂ => Complex.exp (Complex.I * (p.1 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
        exact measurable_Phi ((hf₁ n).comp measurable_snd)
          ((hf₂ n).comp (measurable_snd.add hexp))
          ((hf₃ n).comp (measurable_snd.add (measurable_const.mul hexp)))
      have hm_int : StronglyMeasurable (fun θ : ℝ =>
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
        hm_joint.stronglyMeasurable.integral_prod_right'
      have hfin : IsFiniteMeasure ((MeasureTheory.volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact ⟨hm_int.aestronglyMeasurable, HasFiniteIntegral.of_bounded
        (C := 2 * (Real.pi * (R * H n) ^ 2)) (Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
            Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)]
          calc ∫ z in Metric.ball (0 : ℂ) (R * H n),
                Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
              ≤ ∫ _ in Metric.ball (0 : ℂ) (R * H n), (2 : ℝ) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
                  measurableSet_ball fun z _ => Phi_le_two (hm₁ n z) (hm₂ n _) (hm₃ n _)
                have hm_z : Measurable (fun z : ℂ =>
                    Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                      (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
                  measurable_Phi (hf₁ n) ((hf₂ n).comp (measurable_id.add measurable_const))
                    ((hf₃ n).comp (measurable_id.add measurable_const))
                have : IsFiniteMeasure ((MeasureTheory.volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (R * H n))) :=
                  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
                exact ⟨hm_z.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2)
                  (Eventually.of_forall fun z => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)]
                    exact Phi_le_two (hm₁ n z) (hm₂ n _) (hm₃ n _))⟩
            _ = 2 * (Real.pi * (R * H n) ^ 2) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
                  volume_ball_complex_toReal 0 (mul_pos hR hHn)])⟩
    have hle_int :
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R₁ * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R₂ * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      refine setIntegral_mono_on (hint_θ R₁ hR₁) (hint_θ R₂ hR₂) measurableSet_Ioo fun θ _ => ?_
      exact setIntegral_mono_set (hint θ)
        (Eventually.of_forall fun z => Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)
        (Eventually.of_forall hsub)
    have hcoeff_eq : (1 / (Real.pi * (R₁ * H n) ^ 2)) * (1 / (2 * Real.pi)) =
        (R₂ / R₁) ^ 2 * ((1 / (Real.pi * (R₂ * H n) ^ 2)) * (1 / (2 * Real.pi))) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hR₁.ne', hR₂.ne', hHn.ne', hpi]
    have hcoeff_nn : 0 ≤ (1 / (Real.pi * (R₂ * H n) ^ 2)) * (1 / (2 * Real.pi)) := by positivity
    rw [hcoeff_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle_int hcoeff_nn) (sq_nonneg _)

/-- Compactness transfer of vanishing normalized `Φ`-averages under continuous `[0, 1]` masks. -/
lemma local_phi_mask_transfer {R : ℝ} (hR : 0 < R)
    {H : ℕ → ℝ} (hH : ∀ n, 0 < H n)
    {p₁ p₂ p₃ : ℕ → ℂ → ℝ}
    (hp₁ : ∀ n, Measurable (p₁ n)) (hp₂ : ∀ n, Measurable (p₂ n)) (hp₃ : ∀ n, Measurable (p₃ n))
    (hm₁ : ∀ n z, p₁ n z ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ n z, p₂ n z ∈ Icc (0 : ℝ) 1)
    (hm₃ : ∀ n z, p₃ n z ∈ Icc (0 : ℝ) 1)
    {F₁ F₂ F₃ : ℝ → ℝ}
    (hF₁c : Continuous F₁) (hF₂c : Continuous F₂) (hF₃c : Continuous F₃)
    (hF₁01 : ∀ u, F₁ u ∈ Icc (0 : ℝ) 1) (hF₂01 : ∀ u, F₂ u ∈ Icc (0 : ℝ) 1)
    (hF₃01 : ∀ u, F₃ u ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ a b c : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) 1 →
      Phi a b c = 0 → Phi (F₁ a) (F₂ b) (F₃ c) = 0)
    (htend : Tendsto (fun n =>
      (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
              (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0) := by
  let K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let G : ℝ × ℝ × ℝ → ℝ := fun q => Phi q.1 q.2.1 q.2.2
  let F : ℝ × ℝ × ℝ → ℝ := fun q => Phi (F₁ q.1) (F₂ q.2.1) (F₃ q.2.2)
  have hF_cont : Continuous F :=
    Phi_continuous.comp ((hF₁c.comp continuous_fst).prodMk
      ((hF₂c.comp (continuous_fst.comp continuous_snd)).prodMk
        (hF₃c.comp (continuous_snd.comp continuous_snd))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hCnn, hCbd⟩ := compact_zero_transfer hK Phi_continuous hF_cont
    (fun q hq => Phi_nonneg hq.1.1 hq.2.1.1 hq.2.2.1)
    (fun q hq hG0 => le_of_eq (hzero q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2 hG0))
    (ε := ε / 2) (by positivity)
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hHn := hH n
  have havg_nn : 0 ≤ (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) (R * H n),
          Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
            (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
      setIntegral_nonneg measurableSet_ball fun z _ =>
        Phi_nonneg (hF₁01 _).1 (hF₂01 _).1 (hF₃01 _).1)
  have hG_int_z : ∀ θ : ℝ, IntegrableOn (fun z : ℂ =>
      Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
        (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      (Metric.ball (0 : ℂ) (R * H n)) MeasureTheory.volume := fun θ => by
    have hm_z : Measurable (fun z : ℂ =>
        Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
          (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
      measurable_Phi (hp₁ n) ((hp₂ n).comp (measurable_id.add measurable_const))
        ((hp₃ n).comp (measurable_id.add measurable_const))
    have : IsFiniteMeasure ((MeasureTheory.volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (R * H n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ⟨hm_z.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)]
        exact Phi_le_two (hm₁ n z) (hm₂ n _) (hm₃ n _))⟩
  have hF_int_z : ∀ θ : ℝ, IntegrableOn (fun z : ℂ =>
      Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
        (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      (Metric.ball (0 : ℂ) (R * H n)) MeasureTheory.volume := fun θ => by
    have hm_z : Measurable (fun z : ℂ =>
        Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
          (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) :=
      measurable_Phi (hF₁c.measurable.comp (hp₁ n))
        ((hF₂c.measurable.comp (hp₂ n)).comp (measurable_id.add measurable_const))
        ((hF₃c.measurable.comp (hp₃ n)).comp (measurable_id.add measurable_const))
    have : IsFiniteMeasure ((MeasureTheory.volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) (R * H n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ⟨hm_z.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hF₁01 _).1 (hF₂01 _).1 (hF₃01 _).1)]
        exact Phi_le_two (hF₁01 _) (hF₂01 _) (hF₃01 _))⟩
  have hG_int_θ : IntegrableOn (fun θ : ℝ =>
      ∫ z in Metric.ball (0 : ℂ) (R * H n),
        Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
          (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume := by
    have hm_joint : Measurable (fun p : ℝ × ℂ =>
        Phi (p₁ n p.2) (p₂ n (p.2 + Complex.exp (Complex.I * (p.1 : ℂ))))
          (p₃ n (p.2 + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))))) := by
      have hexp : Measurable (fun p : ℝ × ℂ => Complex.exp (Complex.I * (p.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
      exact measurable_Phi ((hp₁ n).comp measurable_snd)
        ((hp₂ n).comp (measurable_snd.add hexp))
        ((hp₃ n).comp (measurable_snd.add (measurable_const.mul hexp)))
    have hfin : IsFiniteMeasure ((MeasureTheory.volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact ⟨hm_joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 2 * (Real.pi * (R * H n) ^ 2)) (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
          Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)]
        calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) (R * H n), (2 : ℝ) :=
              setIntegral_mono_on (hG_int_z θ) (integrableOn_const (hs := measure_ball_lt_top.ne))
                measurableSet_ball fun z _ => Phi_le_two (hm₁ n z) (hm₂ n _) (hm₃ n _)
          _ = 2 * (Real.pi * (R * H n) ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
                volume_ball_complex_toReal 0 (mul_pos hR hHn)])⟩
  have hF_int_θ : IntegrableOn (fun θ : ℝ =>
      ∫ z in Metric.ball (0 : ℂ) (R * H n),
        Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
          (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume := by
    have hm_joint : Measurable (fun p : ℝ × ℂ =>
        Phi (F₁ (p₁ n p.2)) (F₂ (p₂ n (p.2 + Complex.exp (Complex.I * (p.1 : ℂ)))))
          (F₃ (p₃ n (p.2 + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)))))) := by
      have hexp : Measurable (fun p : ℝ × ℂ => Complex.exp (Complex.I * (p.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
      exact measurable_Phi ((hF₁c.measurable.comp (hp₁ n)).comp measurable_snd)
        ((hF₂c.measurable.comp (hp₂ n)).comp (measurable_snd.add hexp))
        ((hF₃c.measurable.comp (hp₃ n)).comp (measurable_snd.add (measurable_const.mul hexp)))
    have hfin : IsFiniteMeasure ((MeasureTheory.volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact ⟨hm_joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 2 * (Real.pi * (R * H n) ^ 2)) (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
          Phi_nonneg (hF₁01 _).1 (hF₂01 _).1 (hF₃01 _).1)]
        calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) (R * H n), (2 : ℝ) :=
              setIntegral_mono_on (hF_int_z θ) (integrableOn_const (hs := measure_ball_lt_top.ne))
                measurableSet_ball fun z _ => Phi_le_two (hF₁01 _) (hF₂01 _) (hF₃01 _)
          _ = 2 * (Real.pi * (R * H n) ^ 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
                volume_ball_complex_toReal 0 (mul_pos hR hHn)])⟩
  have hstep_z : ∀ θ : ℝ,
      ∫ z in Metric.ball (0 : ℂ) (R * H n),
        Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
          (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤
      (ε / 2) * (Real.pi * (R * H n) ^ 2) +
      C * ∫ z in Metric.ball (0 : ℂ) (R * H n),
        Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
          (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := fun θ => by
    calc _ ≤ ∫ z in Metric.ball (0 : ℂ) (R * H n),
          ((ε / 2) + C * Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
            (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
          refine setIntegral_mono_on (hF_int_z θ)
            ((integrableOn_const (hs := measure_ball_lt_top.ne)).add ((hG_int_z θ).const_mul C))
            measurableSet_ball fun z _ => ?_
          exact hCbd (p₁ n z, p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))),
            p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
            ⟨hm₁ n z, hm₂ n _, hm₃ n _⟩
      _ = (ε / 2) * (Real.pi * (R * H n) ^ 2) +
          C * ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          have hc_int : IntegrableOn (fun _ : ℂ => ε / 2) (Metric.ball (0 : ℂ) (R * H n)) MeasureTheory.volume :=
            integrableOn_const (hs := measure_ball_lt_top.ne)
          rw [integral_add hc_int ((hG_int_z θ).const_mul C),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            volume_ball_complex_toReal 0 (mul_pos hR hHn)]
  have hIoo_vol : MeasureTheory.volume.real (Set.Ioo (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hIoo_ne : MeasureTheory.volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hstep_θ :
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) (R * H n),
          Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
            (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤
      (2 * Real.pi) * ((ε / 2) * (Real.pi * (R * H n) ^ 2)) +
      C * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) (R * H n),
          Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
            (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    calc _ ≤ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ((ε / 2) * (Real.pi * (R * H n) ^ 2) +
            C * ∫ z in Metric.ball (0 : ℂ) (R * H n),
              Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
          setIntegral_mono_on hF_int_θ
            ((integrableOn_const (hs := hIoo_ne)).add (hG_int_θ.const_mul C))
            measurableSet_Ioo fun θ _ => hstep_z θ
      _ = (2 * Real.pi) * ((ε / 2) * (Real.pi * (R * H n) ^ 2)) +
          C * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (R * H n),
              Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          have hc_int : IntegrableOn (fun _ : ℝ => (ε / 2) * (Real.pi * (R * H n) ^ 2))
              (Set.Ioo (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume :=
            integrableOn_const (hs := hIoo_ne)
          rw [integral_add hc_int (hG_int_θ.const_mul C),
            integral_const_mul C, setIntegral_const, smul_eq_mul, hIoo_vol]
  have hG_small := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
      setIntegral_nonneg measurableSet_ball fun z _ =>
        Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1))] at hG_small
  have havg_le :
      (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (F₁ (p₁ n z)) (F₂ (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ)))))
              (F₃ (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤
      ε / 2 + C * ((1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
    have hmul := mul_le_mul_of_nonneg_left hstep_θ
      (show 0 ≤ (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) by positivity)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ((2 * Real.pi) * ((ε / 2) * (Real.pi * (R * H n) ^ 2))) = ε / 2 := by
      field_simp [hR.ne', hHn.ne', hpi]
    linarith [hmul, h1]
  have hCG : C * ((1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) (R * H n),
          Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
            (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) < ε / 2 := by
    have hG_nn : 0 ≤ (1 / (Real.pi * (R * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R * H n),
            Phi (p₁ n z) (p₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
        setIntegral_nonneg measurableSet_ball fun z _ =>
          Phi_nonneg (hm₁ n z).1 (hm₂ n _).1 (hm₃ n _).1)
    calc C * _ ≤ (C + 1) * _ := mul_le_mul_of_nonneg_right (by linarith) hG_nn
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hG_small hC1
      _ = ε / 2 := by field_simp [hC1.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
  linarith

/-- Normalized `Ioo`-version of `Periodization.phi_colorInd_integral_eq_zero`. -/
lemma phi_colorInd_Ioo_eq_zero {H R : ℝ} (hR : 0 < R)
    {c : Graham.Colouring ℝ} (hc : Measurable c)
    (hnull : MeasureTheory.volume (monoComplex H c) = 0) (col : Fin 3) :
    (1 / (Real.pi * R ^ 2)) * (1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) R,
          Phi (colorInd (toComplexColouring c) col z)
              (colorInd (toComplexColouring c) col (z + Complex.exp (Complex.I * (θ : ℂ))))
              (colorInd (toComplexColouring c) col
                (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 := by
  have hz := phi_colorInd_integral_eq_zero hR hc hnull col
  dsimp only at hz
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hz
  have h2 : (1 / (Real.pi * R ^ 2)) * ((1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) R,
          Phi (colorInd (toComplexColouring c) col z)
              (colorInd (toComplexColouring c) col (z + Complex.exp (Complex.I * (θ : ℂ))))
              (colorInd (toComplexColouring c) col
                (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) = 0 :=
    mul_eq_zero_of_right _ hz
  linarith

/-- Indicator cutoff on the torus corresponding to `fromTorus L x ∈ ball 0 R`. -/
def torusBallCutoff (L R : ℝ) (x : Graham.TorusFourier.T2) : ℝ :=
  if Graham.Periodization.fromTorus L x ∈ Metric.ball (0 : ℂ) R then 1 else 0

lemma torusBallCutoff_measurable (L R : ℝ) : Measurable (torusBallCutoff L R) := by
  unfold torusBallCutoff
  exact Measurable.ite (measurableSet_ball.preimage (Graham.Periodization.measurable_fromTorus L))
    measurable_const measurable_const

lemma torusBallCutoff_mem_Icc (L R : ℝ) (x : Graham.TorusFourier.T2) :
    torusBallCutoff L R x ∈ Icc (0 : ℝ) 1 := by
  unfold torusBallCutoff
  split_ifs <;> simp

/-- Closed-annulus energy vanishes whenever open-annulus energy vanishes for all `K > 1`. -/
lemma closed_annulus_tendsto_zero_of_open
    {L r : ℕ → ℝ} {f : ℕ → Graham.TorusFourier.T2 → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (hopen : ∀ K > (1 : ℝ), Tendsto (fun n =>
      ∑' k : Fin 2 → ℤ,
        if 1 / K < r n * Graham.TorusFourier.freqNorm (L n) k ∧
           r n * Graham.TorusFourier.freqNorm (L n) k < K
        then Graham.TorusFourier.energy (f n) k else 0) atTop (𝓝 0)) :
    ∀ K > (1 : ℝ), Tendsto (fun n =>
      ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * Graham.TorusFourier.freqNorm (L n) k ∧
           r n * Graham.TorusFourier.freqNorm (L n) k ≤ K
        then Graham.TorusFourier.energy (f n) k else 0) atTop (𝓝 0) := by
  intro K hK
  have h2K : 1 < 2 * K := by linarith
  refine squeeze_zero (fun n => tsum_nonneg fun k => by
      split_ifs <;> [exact Graham.TorusFourier.energy_nonneg (f n) k; exact le_rfl])
    (fun n => ?_) (hopen (2 * K) h2K)
  have hsum_base : Summable (fun k : Fin 2 → ℤ => Graham.TorusFourier.energy (f n) k) :=
    Graham.TorusFourier.summable_energy (Graham.TorusFourier.memLp_of_Icc (hf_meas n) (hf01 n))
  have hsum_le : Summable (fun k : Fin 2 → ℤ =>
      if 1 / K ≤ r n * Graham.TorusFourier.freqNorm (L n) k ∧
         r n * Graham.TorusFourier.freqNorm (L n) k ≤ K
      then Graham.TorusFourier.energy (f n) k else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact Graham.TorusFourier.energy_nonneg (f n) k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact Graham.TorusFourier.energy_nonneg (f n) k])
      hsum_base
  have hsum_lt : Summable (fun k : Fin 2 → ℤ =>
      if 1 / (2 * K) < r n * Graham.TorusFourier.freqNorm (L n) k ∧
         r n * Graham.TorusFourier.freqNorm (L n) k < 2 * K
      then Graham.TorusFourier.energy (f n) k else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact Graham.TorusFourier.energy_nonneg (f n) k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact Graham.TorusFourier.energy_nonneg (f n) k])
      hsum_base
  refine hsum_le.tsum_le_tsum (fun k => ?_) hsum_lt
  by_cases hcond : 1 / K ≤ r n * Graham.TorusFourier.freqNorm (L n) k ∧
      r n * Graham.TorusFourier.freqNorm (L n) k ≤ K
  · have hcond' : 1 / (2 * K) < r n * Graham.TorusFourier.freqNorm (L n) k ∧
        r n * Graham.TorusFourier.freqNorm (L n) k < 2 * K := by
      have hKpos : 0 < K := by linarith
      have hdiv : 1 / (2 * K) < 1 / K := one_div_lt_one_div_of_lt hKpos (by linarith)
      exact ⟨lt_of_lt_of_le hdiv hcond.1, lt_of_le_of_lt hcond.2 (by linarith)⟩
    simp only [hcond, hcond', le_rfl]
  · simp only [hcond, ↓reduceIte]
    split_ifs <;> [exact Graham.TorusFourier.energy_nonneg (f n) k; exact le_rfl]

/-! ### 2. Local planar smoothing interface and Lipschitz lemmas for `gK`, `lK` -/

/-- Sequential local planar smoothing property (discharged by `TorusSmoothing.local_smoothing_seq hCI`). -/
def LocalSmoothingProp : Prop :=
  ∀ {R_in R_trunc : ℝ}, 0 < R_in → R_in + 4 ≤ R_trunc → R_trunc ≤ 400 →
    ∀ {H r : ℕ → ℝ}, Tendsto H atTop atTop → (∀ n, 2 ≤ H n) →
    (∀ n, 0 < r n) → (∀ n, r n ≤ (H n) ^ (-(1 : ℝ) / 5)) →
    ∀ {f₁ f₂ f₃ : ℕ → ℂ → ℝ},
    (∀ n, Measurable (f₁ n)) → (∀ n, Measurable (f₂ n)) → (∀ n, Measurable (f₃ n)) →
    (∀ n z, f₁ n z ∈ Icc (0 : ℝ) 1) → (∀ n z, f₂ n z ∈ Icc (0 : ℝ) 1) →
    (∀ n z, f₃ n z ∈ Icc (0 : ℝ) 1) →
    (∀ K > (1 : ℝ), Tendsto (fun n => annulusEnergy (1000 * H n) (r n) K
      (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₁ n))) atTop (𝓝 0)) →
    (∀ K > (1 : ℝ), Tendsto (fun n => annulusEnergy (1000 * H n) (r n) K
      (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₂ n))) atTop (𝓝 0)) →
    (∀ K > (1 : ℝ), Tendsto (fun n => annulusEnergy (1000 * H n) (H n * r n) K
      (Graham.Periodization.periodize (1000 * H n) (R_trunc * H n) (f₃ n))) atTop (𝓝 0)) →
    Tendsto (fun n =>
      (1 / (Real.pi * (R_trunc * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R_trunc * H n),
            Phi (f₁ n z) (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0) →
    Tendsto (fun n =>
      (1 / (Real.pi * (R_in * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R_in * H n),
            Phi (diskAvg (r n) (f₁ n) z)
                (diskAvg (r n) (f₂ n) (z + Complex.exp (Complex.I * (θ : ℂ))))
                (diskAvg (H n * r n) (f₃ n)
                  (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0)

lemma abs_gK_sub_le (k : ℕ) (u v : ℝ) : |gK k u - gK k v| ≤ (k : ℝ) * |u - v| := by
  unfold gK
  calc |clamp (1 + (k : ℝ) * (u - 1 / 2)) - clamp (1 + (k : ℝ) * (v - 1 / 2))|
      ≤ |(1 + (k : ℝ) * (u - 1 / 2)) - (1 + (k : ℝ) * (v - 1 / 2))| := abs_clamp_sub_le _ _
    _ = |(k : ℝ) * (u - v)| := by ring_nf
    _ = (k : ℝ) * |u - v| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

lemma abs_lK_sub_le (k : ℕ) (u v : ℝ) : |lK k u - lK k v| ≤ (k : ℝ) * |u - v| := by
  unfold lK
  calc |clamp ((k : ℝ) * u - 3) - clamp ((k : ℝ) * v - 3)|
      ≤ |((k : ℝ) * u - 3) - ((k : ℝ) * v - 3)| := abs_clamp_sub_le _ _
    _ = |(k : ℝ) * (u - v)| := by ring_nf
    _ = (k : ℝ) * |u - v| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-! ### 3. Initial-scale uniform bound (Appendix B) -/

/-- Uniform smallness of the bad proportion across all scales `s ∈ [H_n⁻⁵, H_n⁻¹]` and all
centres `x₀ : ℂ`, for any counterexample sequence `(H_n, c_n)` with `H_n → ∞`. -/
theorem initial_scale_uniform_bound (hLS : LocalSmoothingProp)
    {H : ℕ → ℝ} (hH_tendsto : Tendsto H atTop atTop) (hH_ge : ∀ n, 10 ≤ H n)
    {c : ℕ → Graham.Colouring ℝ} (hc_meas : ∀ n, Measurable (c n))
    (hnull : ∀ n, MeasureTheory.volume (monoComplex (H n) (c n)) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 6), ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ s ∈ Icc ((H n) ^ (-(5 : ℝ))) ((H n) ^ (-(1 : ℝ))), ∀ center : ℂ,
        (Real.pi * (H n) ^ 2)⁻¹ *
          (MeasureTheory.volume
            (Metric.ball center (H n) ∩
              {x : ℂ | ∃ col : Fin 3,
                diskAvg ((H n) ^ ((1 : ℝ) / 10))
                  (fun z => rampL δ (diskAvg s (colorInd (toComplexColouring (c n)) col) z)) x ≤
                  2 / 5})).toReal < η := by
  by_contra hcontra
  push Not at hcontra
  -- For each `m`, choose `δ₁ m = 1 / (10 * (m + 1)) ∈ (0, 1/6)` and `N₀ = m` to extract a failing
  -- index `n_m ≥ m`, radius `s_m ∈ [H_{n_m}⁻⁵, H_{n_m}⁻¹]`, and centre `x_m : ℂ`.
  have hex : ∀ m : ℕ, ∃ n ≥ m, ∃ s ∈ Icc ((H n) ^ (-(5 : ℝ))) ((H n) ^ (-(1 : ℝ))),
      ∃ center : ℂ,
        η ≤ (Real.pi * (H n) ^ 2)⁻¹ *
          (MeasureTheory.volume
            (Metric.ball center (H n) ∩
              {x : ℂ | ∃ col : Fin 3,
                diskAvg ((H n) ^ ((1 : ℝ) / 10))
                  (fun z => rampL (1 / (10 * ((m : ℝ) + 1)))
                    (diskAvg s (colorInd (toComplexColouring (c n)) col) z)) x ≤
                  2 / 5})).toReal := fun m => by
    have hδm : 1 / (10 * ((m : ℝ) + 1)) ∈ Ioo (0 : ℝ) (1 / 6) := by
      constructor
      · positivity
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
    exact hcontra (1 / (10 * ((m : ℝ) + 1))) hδm m
  choose idx hidx_ge s₁ hs₁_mem center₁ hfail₁ using hex
  let H₁ : ℕ → ℝ := fun m => H (idx m)
  let δ₁ : ℕ → ℝ := fun m => 1 / (10 * ((m : ℝ) + 1))
  let c₁ : ℕ → Graham.Colouring ℝ := fun m => translateColouring (c (idx m)) (center₁ m)
  let c₁C : ℕ → ℂ → Fin 3 := fun m => toComplexColouring (c₁ m)
  have hH₁_tendsto : Tendsto H₁ atTop atTop :=
    hH_tendsto.comp (tendsto_atTop_mono hidx_ge tendsto_id)
  have hH₁_ge : ∀ m, 10 ≤ H₁ m := fun m => hH_ge (idx m)
  have hc₁_meas : ∀ m, Measurable (c₁ m) := fun m =>
    measurable_translateColouring (hc_meas (idx m)) (center₁ m)
  have hc₁C_meas : ∀ m, Measurable (c₁C m) := fun m => measurable_toComplexColouring (hc₁_meas m)
  have hnull₁ : ∀ m, MeasureTheory.volume (monoComplex (H₁ m) (c₁ m)) = 0 := fun m =>
    monoComplex_translate_null (hnull (idx m)) (center₁ m)
  have hδ₁_pos : ∀ m, 0 < δ₁ m := fun m => by dsimp only [δ₁]; positivity
  have hδ₁_tendsto : Tendsto δ₁ atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : δ₁ = fun m : ℕ => (1 / 10 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
      ext m; dsimp only [δ₁]; field_simp
    rw [h2]
    simpa using h1.const_mul (1 / 10 : ℝ)
  -- Enumerate the base colour indicators and all rational-trial masked disk averages.
  let Tag := Fin 3 ⊕ (ℚ × Fin 8 × ℕ × Fin 3 × Bool)
  have : Nonempty Tag := ⟨Sum.inl 0⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Tag
  let F : ℕ → ℕ → Graham.TorusFourier.T2 → ℝ := fun t m x =>
    match enum t with
    | Sum.inl col =>
        Graham.Periodization.periodize (1000 * H₁ m) (50 * H₁ m) (colorInd (c₁C m) col) x
    | Sum.inr (q, i, k, col, isG) =>
        torusBallCutoff (1000 * H₁ m) (36 * H₁ m) x *
          (if isG then gK k else lK k)
            (Graham.TorusFourier.torusDiskAvg (1000 * H₁ m)
              (H₁ m * (H₁ m) ^ ((q : ℝ) + -((i.1 : ℕ) : ℝ)))
              (Graham.Periodization.periodize (1000 * H₁ m) (50 * H₁ m) (colorInd (c₁C m) col)) x)
  have hF_meas : ∀ t m, Measurable (F t m) := fun t m => by
    dsimp only [F]
    cases enum t with
    | inl col =>
        exact Graham.Periodization.periodize_measurable (colorInd_measurable (hc₁C_meas m) col)
    | inr p =>
        rcases p with ⟨q, i, k, col, isG⟩
        have hg_m : Measurable (if isG then gK k else lK k) := by
          cases isG
          · exact (lK_continuous k).measurable
          · exact (gK_continuous k).measurable
        exact (torusBallCutoff_measurable _ _).mul
          (hg_m.comp (Graham.Periodization.torusDiskAvg_measurable
            (Graham.Periodization.periodize_measurable (colorInd_measurable (hc₁C_meas m) col))))
  have hF01 : ∀ t m x, F t m x ∈ Icc (0 : ℝ) 1 := fun t m x => by
    dsimp only [F]
    cases enum t with
    | inl col =>
        exact Graham.Periodization.periodize_mem_Icc (colorInd_mem_Icc (c₁C m) col) x
    | inr p =>
        rcases p with ⟨q, i, k, col, isG⟩
        have hχ := torusBallCutoff_mem_Icc (1000 * H₁ m) (36 * H₁ m) x
        have hg : ∀ u : ℝ, (if isG then gK k else lK k) u ∈ Icc (0 : ℝ) 1 := fun u => by
          cases isG
          · exact lK_mem_Icc k u
          · exact gK_mem_Icc k u
        exact ⟨mul_nonneg hχ.1 (hg _).1,
          (mul_le_mul_of_nonneg_left (hg _).2 hχ.1).trans (by linarith [hχ.2])⟩
  -- Simultaneous diagonal gap selection for `β_gap ∈ (-1/2, -1/3)` and `J = ℤ`.
  let J : Set ℝ := Set.range (fun z : ℤ => (z : ℝ))
  have hJ : J.Countable := Set.countable_range _
  obtain ⟨φ, β_gap, hφ_mono, hβ_mem, hcont, hgap⟩ :=
    exists_torus_gap_exponent (L := fun m => 1000 * H₁ m) (s0 := H₁) (H := H₁)
      hH₁_tendsto (fun m => by linarith [hH₁_ge m]) (fun m => by linarith [hH₁_ge m])
      F hF_meas hF01 hJ (show (-(1 : ℝ) / 2) < -(1 : ℝ) / 3 by norm_num)
  let α : ℝ := -β_gap
  have hα_mem : α ∈ Ioo ((1 : ℝ) / 3) (1 / 2) := by
    dsimp only [α]; constructor <;> linarith [hβ_mem.1, hβ_mem.2]
  let H₂ : ℕ → ℝ := fun n => H₁ (φ n)
  let c₂ : ℕ → Graham.Colouring ℝ := fun n => c₁ (φ n)
  let c₂C : ℕ → ℂ → Fin 3 := fun n => c₁C (φ n)
  have hH₂_tendsto : Tendsto H₂ atTop atTop := hH₁_tendsto.comp hφ_mono.tendsto_atTop
  have hH₂_ge : ∀ n, 10 ≤ H₂ n := fun n => hH₁_ge (φ n)
  have hc₂_meas : ∀ n, Measurable (c₂ n) := fun n => hc₁_meas (φ n)
  have hc₂C_meas : ∀ n, Measurable (c₂C n) := fun n => hc₁C_meas (φ n)
  have hnull₂ : ∀ n, MeasureTheory.volume (monoComplex (H₂ n) (c₂ n)) = 0 := fun n => hnull₁ (φ n)
  -- Helper: `H₂ n * (H₂ n)^(β_gap + (-(i : ℝ))) = indRadius (H₂ n) α i`.
  have hrad_eq : ∀ (n i : ℕ),
      H₂ n * (H₂ n) ^ (β_gap + -((i : ℕ) : ℝ)) = indRadius (H₂ n) α i := fun n i => by
    have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
    unfold indRadius
    calc H₂ n * (H₂ n) ^ (β_gap + -((i : ℕ) : ℝ))
        = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (β_gap + -((i : ℕ) : ℝ)) := by rw [Real.rpow_one]
      _ = (H₂ n) ^ (1 + (β_gap + -((i : ℕ) : ℝ))) := (Real.rpow_add hHn _ _).symm
      _ = (H₂ n) ^ (1 - α - (i : ℝ)) := by congr 1; dsimp only [α]; ring
  -- Helper: base colour indicator annulus energy vanishes at `indRadius (H₂ n) α i`.
  have hbase_gap : ∀ (i : ℕ) (col : Fin 3), ∀ K > (1 : ℝ),
      Tendsto (fun n => annulusEnergy (1000 * H₂ n) (indRadius (H₂ n) α i) K
        (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col)))
        atTop (𝓝 0) := fun i col K hK => by
    obtain ⟨t, ht⟩ := henum (Sum.inl col)
    have hF_eq : ∀ n, F t (φ n) =
        Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col) := fun n => by
      ext x; dsimp only [F]; rw [ht]
    have hj_mem : -((i : ℕ) : ℝ) ∈ J := ⟨-(i : ℤ), by simp⟩
    have hg := hgap t (-((i : ℕ) : ℝ)) hj_mem K hK
    dsimp only [H₂, c₂C] at hF_eq hrad_eq ⊢
    simpa only [hF_eq, hrad_eq] using hg
  -- Helper: Eq. (6) on `B(0, 40 H₂ n)` for `1 ≤ i ≤ 7`.
  have heq6 : ∀ (i : ℕ), 1 ≤ i → i ≤ 7 → ∀ col : Fin 3,
      Tendsto (fun n =>
        (1 / (Real.pi * (40 * H₂ n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ x in Metric.ball (0 : ℂ) (40 * H₂ n),
              Phi (pAvg (H₂ n) α (c₂C n) i col x)
                  (pAvg (H₂ n) α (c₂C n) i col (x + Complex.exp (Complex.I * (θ : ℂ))))
                  (pAvg (H₂ n) α (c₂C n) (i - 1) col
                    (x + Complex.I * (H₂ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        atTop (𝓝 0) := fun i hi1 hi7 col => by
    have hHr : ∀ n, H₂ n * indRadius (H₂ n) α i = indRadius (H₂ n) α (i - 1) := fun n => by
      have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
      unfold indRadius
      calc H₂ n * (H₂ n) ^ (1 - α - (i : ℝ))
          = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (1 - α - (i : ℝ)) := by rw [Real.rpow_one]
        _ = (H₂ n) ^ (1 + (1 - α - (i : ℝ))) := (Real.rpow_add hHn _ _).symm
        _ = (H₂ n) ^ (1 - α - ((i - 1 : ℕ) : ℝ)) := by
            congr 1
            have hi_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
              rw [Nat.cast_sub hi1, Nat.cast_one]
            linarith
    have hr_le : ∀ n, indRadius (H₂ n) α i ≤ (H₂ n) ^ (-(1 : ℝ) / 5) := fun n => by
      unfold indRadius
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [hH₂_ge n]) ?_
      have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      linarith [hα_mem.1]
    have h0_tendsto : Tendsto (fun n =>
        (1 / (Real.pi * (50 * H₂ n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (50 * H₂ n),
              Phi (colorInd (c₂C n) col z)
                  (colorInd (c₂C n) col (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (colorInd (c₂C n) col
                    (z + Complex.I * (H₂ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        atTop (𝓝 0) := by
      have hzero : ∀ n,
          (1 / (Real.pi * (50 * H₂ n) ^ 2)) * (1 / (2 * Real.pi)) *
            ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ∫ z in Metric.ball (0 : ℂ) (50 * H₂ n),
                Phi (colorInd (c₂C n) col z)
                    (colorInd (c₂C n) col (z + Complex.exp (Complex.I * (θ : ℂ))))
                    (colorInd (c₂C n) col
                      (z + Complex.I * (H₂ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 :=
        fun n => phi_colorInd_Ioo_eq_zero (by linarith [hH₂_ge n]) (hc₂_meas n) (hnull₂ n) col
      simp_rw [hzero]
      exact tendsto_const_nhds
    have hsm := hLS (R_in := 40) (R_trunc := 50) (by norm_num) (by norm_num) (by norm_num)
      (r := fun n => indRadius (H₂ n) α i)
      hH₂_tendsto (fun n => by linarith [hH₂_ge n])
      (fun n => Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _) hr_le
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (hbase_gap i col) (hbase_gap i col)
      (fun K hK => by
        have h := hbase_gap (i - 1) col K hK
        simp_rw [← hHr] at h
        exact h)
      h0_tendsto
    simp_rw [hHr] at hsm
    exact hsm
  -- Helper: annulus energy for masked `gK k ∘ pAvg i` or `lK k ∘ pAvg i` at `indRadius (H₂ n) α j'`.
  have hmasked_gap : ∀ (i : Fin 8) (k : ℕ) (col : Fin 3) (isG : Bool) (j' : ℕ),
      ∀ K > (1 : ℝ),
        Tendsto (fun n => annulusEnergy (1000 * H₂ n) (indRadius (H₂ n) α j') K
          (Graham.Periodization.periodize (1000 * H₂ n) (36 * H₂ n)
            (fun z => (if isG then gK k else lK k) (pAvg (H₂ n) α (c₂C n) i.1 col z))))
          atTop (𝓝 0) := fun i k col isG j' K hK => by
    obtain ⟨t_base, ht_base⟩ := henum (Sum.inl col)
    have hF_base : ∀ n, F t_base (φ n) =
        Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col) := fun n => by
      ext x; dsimp only [F]; rw [ht_base]
    have hper_eq : ∀ n,
        Graham.Periodization.periodize (1000 * H₂ n) (36 * H₂ n)
          (fun z => (if isG then gK k else lK k) (pAvg (H₂ n) α (c₂C n) i.1 col z)) =
        fun x => torusBallCutoff (1000 * H₂ n) (36 * H₂ n) x *
          (if isG then gK k else lK k)
            (Graham.TorusFourier.torusDiskAvg (1000 * H₂ n)
              (H₂ n * (H₂ n) ^ (β_gap + -((i.1 : ℕ) : ℝ)))
              (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col)) x) := fun n => by
      have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
      have hrad_le_H : indRadius (H₂ n) α i.1 ≤ H₂ n := by
        unfold indRadius
        calc (H₂ n) ^ (1 - α - (i.1 : ℝ)) ≤ (H₂ n) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hH₂_ge n]) (by
                have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
                linarith [hα_mem.1])
          _ = H₂ n := Real.rpow_one _
      rw [hrad_eq n i.1]
      exact periodize_comp_diskAvg_eq (L := 1000 * H₂ n) (r := indRadius (H₂ n) α i.1)
        (R := 36 * H₂ n) (R' := 50 * H₂ n)
        (by positivity) (Real.rpow_pos_of_pos hHn _) (by linarith) (by linarith)
        (if isG then gK k else lK k) (colorInd (c₂C n) col)
    simp_rw [hper_eq]
    have hg_meas : Measurable (if isG then gK k else lK k) := by
      cases isG
      · exact (lK_continuous k).measurable
      · exact (gK_continuous k).measurable
    have hg01 : ∀ u, (if isG then gK k else lK k) u ∈ Icc (0 : ℝ) 1 := fun u => by
      cases isG
      · exact lK_mem_Icc k u
      · exact gK_mem_Icc k u
    have hg_lip : ∀ u v, |(if isG then gK k else lK k) u - (if isG then gK k else lK k) v| ≤
        (k : ℝ) * |u - v| := fun u v => by
      cases isG
      · exact abs_lK_sub_le k u v
      · exact abs_gK_sub_le k u v
    have hcont_i : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
        Graham.TorusGapSelection.cumEnergy (1000 * H₂ n) (H₂ n) (H₂ n)
          (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col))
          (-(β_gap + -((i.1 : ℕ) : ℝ)) + δ) -
        Graham.TorusGapSelection.cumEnergy (1000 * H₂ n) (H₂ n) (H₂ n)
          (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col))
          (-(β_gap + -((i.1 : ℕ) : ℝ)) - δ) < ε := fun ε hε => by
      have hj_mem : -((i.1 : ℕ) : ℝ) ∈ J := ⟨-(i.1 : ℤ), by simp⟩
      simpa only [hF_base] using hcont t_base (-((i.1 : ℕ) : ℝ)) hj_mem ε hε
    have hrat : ∀ q : ℚ, Tendsto (fun n =>
        annulusEnergy (1000 * H₂ n) (indRadius (H₂ n) α j') K
          (fun x => torusBallCutoff (1000 * H₂ n) (36 * H₂ n) x *
            (if isG then gK k else lK k)
              (Graham.TorusFourier.torusDiskAvg (1000 * H₂ n)
                (H₂ n * (H₂ n) ^ ((q : ℝ) + -((i.1 : ℕ) : ℝ)))
                (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col)) x)))
        atTop (𝓝 0) := fun q => by
      obtain ⟨t_q, ht_q⟩ := henum (Sum.inr (q, i, k, col, isG))
      have hFq_eq : ∀ n, F t_q (φ n) =
          fun x => torusBallCutoff (1000 * H₂ n) (36 * H₂ n) x *
            (if isG then gK k else lK k)
              (Graham.TorusFourier.torusDiskAvg (1000 * H₂ n)
                (H₂ n * (H₂ n) ^ ((q : ℝ) + -((i.1 : ℕ) : ℝ)))
                (Graham.Periodization.periodize (1000 * H₂ n) (50 * H₂ n) (colorInd (c₂C n) col)) x) := fun n => by
        ext x; dsimp only [F]; rw [ht_q]
      have hj'_mem : -((j' : ℕ) : ℝ) ∈ J := ⟨-(j' : ℤ), by simp⟩
      have hg := hgap t_q (-((j' : ℕ) : ℝ)) hj'_mem K hK
      dsimp only [H₂, c₂C] at hFq_eq hrad_eq ⊢
      simpa only [hFq_eq, hrad_eq] using hg
    exact annulusEnergy_comp_lipschitz_tendsto_zero
      (L := fun n => 1000 * H₂ n) (s0 := H₂) (H := H₂) (r' := fun n => indRadius (H₂ n) α j')
      hH₂_tendsto (fun n => by linarith [hH₂_ge n]) (fun n => by linarith [hH₂_ge n])
      (fun n => Graham.Periodization.periodize_measurable (colorInd_measurable (hc₂C_meas n) col))
      (fun n x => Graham.Periodization.periodize_mem_Icc (colorInd_mem_Icc (c₂C n) col) x)
      hcont_i (Nat.cast_nonneg k) hg_meas hg01 hg_lip
      (fun n => torusBallCutoff_measurable _ _) (fun n x => torusBallCutoff_mem_Icc _ _ x) hrat
  -- Assemble `InitialScaleSeq` and apply `contradiction_of_failing_scale`.
  let S : InitialScaleSeq :=
    { H := H₂
      c := c₂C
      α := α
      hH_tendsto := hH₂_tendsto
      hH_ge := hH₂_ge
      hc_meas := hc₂C_meas
      hα_mem := hα_mem
      eq6_tendsto := heq6
      p0_shift_tendsto := fun col => by
        have hr0_le : ∀ᶠ n in atTop, indRadius (H₂ n) α 0 ≤ H₂ n :=
          Eventually.of_forall fun n => by
            unfold indRadius
            calc (H₂ n) ^ (1 - α - ((0 : ℕ) : ℝ)) ≤ (H₂ n) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [hH₂_ge n]) (by simp; linarith [hα_mem.1])
              _ = H₂ n := Real.rpow_one _
        exact diskAvg_shift_L1_tendsto_zero_of_gap hH₂_ge
          (fun n => Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _) hr0_le
          (fun n => colorInd_measurable (hc₂C_meas n) col)
          (fun n z => colorInd_mem_Icc (c₂C n) col z)
          (hbase_gap 0 col)
      eq7_tendsto := fun i hi1 hi7 k hk10 col => by
        have hHr : ∀ n, H₂ n * indRadius (H₂ n) α 1 = outerRadius (H₂ n) α (i - 1) := fun n => by
          have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
          have hle6 : i - 1 ≤ 6 := by omega
          unfold outerRadius indRadius
          simp only [hle6, ↓reduceIte]
          calc H₂ n * (H₂ n) ^ (1 - α - ((1 : ℕ) : ℝ))
              = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (1 - α - ((1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
            _ = (H₂ n) ^ (1 + (1 - α - ((1 : ℕ) : ℝ))) := (Real.rpow_add hHn _ _).symm
            _ = (H₂ n) ^ (1 - α - ((0 : ℕ) : ℝ)) := by
                congr 1; simp only [Nat.cast_one, Nat.cast_zero]; ring
        have hr1_le : ∀ n, indRadius (H₂ n) α 1 ≤ (H₂ n) ^ (-(1 : ℝ) / 5) := fun n => by
          unfold indRadius
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [hH₂_ge n]) ?_
          simp; linarith [hα_mem.1]
        have heq6_36 := local_phi_shrink_ball (R₁ := 36) (R₂ := 40) (by norm_num) (by norm_num)
          (fun n => by linarith [hH₂_ge n])
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (heq6 i hi1 hi7 col)
        have hmask36 := local_phi_mask_transfer (R := 36) (by norm_num)
          (fun n => by linarith [hH₂_ge n])
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n => diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col))
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (fun n z => diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _)
            (colorInd_measurable (hc₂C_meas n) col) (colorInd_mem_Icc (c₂C n) col) z)
          (gK_continuous k) (gK_continuous k) (lK_continuous k)
          (gK_mem_Icc k) (gK_mem_Icc k) (lK_mem_Icc k)
          (fun a b c ha hb hc h0 => Phi_gK_gK_lK_eq_zero hk10 ha hb hc h0)
          heq6_36
        have hgap_g : ∀ K > (1 : ℝ), Tendsto (fun n =>
            annulusEnergy (1000 * H₂ n) (indRadius (H₂ n) α 1) K
              (Graham.Periodization.periodize (1000 * H₂ n) (36 * H₂ n)
                (fun z => gK k (pAvg (H₂ n) α (c₂C n) i col z)))) atTop (𝓝 0) :=
          hmasked_gap ⟨i, by omega⟩ k col true 1
        have hgap_l : ∀ K > (1 : ℝ), Tendsto (fun n =>
            annulusEnergy (1000 * H₂ n) (H₂ n * indRadius (H₂ n) α 1) K
              (Graham.Periodization.periodize (1000 * H₂ n) (36 * H₂ n)
                (fun z => lK k (pAvg (H₂ n) α (c₂C n) (i - 1) col z)))) atTop (𝓝 0) := fun K hK => by
          have hHr0_all : ∀ n, H₂ n * indRadius (H₂ n) α 1 = indRadius (H₂ n) α 0 := fun n => by
            have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
            unfold indRadius
            calc H₂ n * (H₂ n) ^ (1 - α - ((1 : ℕ) : ℝ))
                = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (1 - α - ((1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
              _ = (H₂ n) ^ (1 + (1 - α - ((1 : ℕ) : ℝ))) := (Real.rpow_add hHn _ _).symm
              _ = (H₂ n) ^ (1 - α - ((0 : ℕ) : ℝ)) := by
                  congr 1; simp only [Nat.cast_one, Nat.cast_zero]; ring
          have h := hmasked_gap ⟨i - 1, by omega⟩ k col false 0 K hK
          simp_rw [← hHr0_all] at h
          exact h
        have hsm := hLS (R_in := 30) (R_trunc := 36) (by norm_num) (by norm_num) (by norm_num)
          (r := fun n => indRadius (H₂ n) α 1)
          hH₂_tendsto (fun n => by linarith [hH₂_ge n])
          (fun n => Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _) hr1_le
          (f₁ := fun n z => gK k (pAvg (H₂ n) α (c₂C n) i col z))
          (f₂ := fun n z => gK k (pAvg (H₂ n) α (c₂C n) i col z))
          (f₃ := fun n z => lK k (pAvg (H₂ n) α (c₂C n) (i - 1) col z))
          (fun n => (gK_continuous k).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col)))
          (fun n => (gK_continuous k).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col)))
          (fun n => (lK_continuous k).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₂C_meas n) col)))
          (fun n z => gK_mem_Icc k _) (fun n z => gK_mem_Icc k _) (fun n z => lK_mem_Icc k _)
          hgap_g hgap_g hgap_l hmask36
        simp_rw [hHr] at hsm
        exact hsm }
  exact S.contradiction_of_failing_scale hη
    (fun n => (hs₁_mem (φ n)).1)
    (fun n => (hs₁_mem (φ n)).2)
    (fun n => hδ₁_pos (φ n))
    (hδ₁_tendsto.comp hφ_mono.tendsto_atTop)
    (fun n => by
      have hf := hfail₁ (φ n)
      rw [← volume_bad_ball_translate (H₁ (φ n)) ((H₁ (φ n)) ^ ((1 : ℝ) / 10))
        (δ₁ (φ n)) (s₁ (φ n)) (c (idx (φ n))) (center₁ (φ n))] at hf
      rw [Measure.real_def, div_eq_inv_mul]
      exact hf)

/-! ### 4. Building `PathStageSeq η` and closing `Graham.Inputs.measurable` -/

/-- Build a `PathStageSeq η` for any `η ∈ (0, 1/6)` from a counterexample sequence `(H_n, c_n)`. -/
theorem build_path_stage_seq (hLS : LocalSmoothingProp)
    {H : ℕ → ℝ} (hH_tendsto : Tendsto H atTop atTop) (hH_ge : ∀ n, 100 ≤ H n)
    {c : ℕ → Graham.Colouring ℝ} (hc_meas : ∀ n, Measurable (c n))
    (hnull : ∀ n, MeasureTheory.volume (monoComplex (H n) (c n)) = 0)
    {η : ℝ} (hη0 : 0 < η) (hη6 : η < 1 / 6) :
    Nonempty (PathStageSeq η) := by
  obtain ⟨δ, hδ_mem, N₀, hN₀⟩ := initial_scale_uniform_bound hLS hH_tendsto
    (fun n => by linarith [hH_ge n]) hc_meas hnull hη0
  -- Shift past `N₀` and apply `DiskAvg.exists_first_exceptional_scale` at each `n`.
  let H₀ : ℕ → ℝ := fun n => H (n + N₀)
  let c₀ : ℕ → Graham.Colouring ℝ := fun n => c (n + N₀)
  have hH₀_tendsto : Tendsto H₀ atTop atTop :=
    hH_tendsto.comp (tendsto_add_atTop_nat N₀)
  have hH₀_ge : ∀ n, 100 ≤ H₀ n := fun n => hH_ge (n + N₀)
  have hc₀_meas : ∀ n, Measurable (c₀ n) := fun n => hc_meas (n + N₀)
  have hnull₀ : ∀ n, MeasureTheory.volume (monoComplex (H₀ n) (c₀ n)) = 0 := fun n => hnull (n + N₀)
  have hex_scale : ∀ n : ℕ, ∃ j : ℕ,
      (∃ center : ℂ, η ≤ (Real.pi * (H₀ n) ^ 2)⁻¹ *
        (MeasureTheory.volume
          (Metric.ball center (H₀ n) ∩
            {x : ℂ | ∃ col : Fin 3,
              diskAvg ((H₀ n) ^ ((1 : ℝ) / 10))
                (fun z => rampL δ (diskAvg ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j)
                  (colorInd (toComplexColouring (c₀ n)) col) z)) x ≤ 2 / 5})).toReal) ∧
      ∀ j' < j, ∀ center : ℂ,
        (Real.pi * (H₀ n) ^ 2)⁻¹ *
          (MeasureTheory.volume
            (Metric.ball center (H₀ n) ∩
              {x : ℂ | ∃ col : Fin 3,
                diskAvg ((H₀ n) ^ ((1 : ℝ) / 10))
                  (fun z => rampL δ (diskAvg ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j')
                    (colorInd (toComplexColouring (c₀ n)) col) z)) x ≤ 2 / 5})).toReal < η :=
    fun n => Graham.DiskAvg.exists_first_exceptional_scale
      (measurable_toComplexColouring (hc₀_meas n))
      (by linarith [hH₀_ge n]) (Real.rpow_pos_of_pos (by linarith [hH₀_ge n]) _)
      hδ_mem.1 (by linarith [hδ_mem.2]) hη6
  choose j₀ hj₀_ex hj₀_min using hex_scale
  choose center₀ hcenter₀ using hj₀_ex
  let s₀ : ℕ → ℝ := fun n => (H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ (j₀ n)
  let c₁ : ℕ → Graham.Colouring ℝ := fun n => translateColouring (c₀ n) (center₀ n)
  let c₁C : ℕ → ℂ → Fin 3 := fun n => toComplexColouring (c₁ n)
  have hc₁_meas : ∀ n, Measurable (c₁ n) := fun n =>
    measurable_translateColouring (hc₀_meas n) (center₀ n)
  have hc₁C_meas : ∀ n, Measurable (c₁C n) := fun n => measurable_toComplexColouring (hc₁_meas n)
  have hnull₁ : ∀ n, MeasureTheory.volume (monoComplex (H₀ n) (c₁ n)) = 0 := fun n =>
    monoComplex_translate_null (hnull₀ n) (center₀ n)
  have hs₀_pos : ∀ n, 0 < s₀ n := fun n => by
    dsimp only [s₀]
    have hHn : 0 < H₀ n := by linarith [hH₀_ge n]
    positivity
  have hs₀_lt : ∀ n, s₀ n < (H₀ n) ^ (-(5 : ℝ)) := fun n => by
    by_contra hge
    push Not at hge
    have hs_hi : s₀ n ≤ (H₀ n) ^ (-(1 : ℝ)) := by
      dsimp only [s₀]
      rw [Real.rpow_neg_one]
      have hpow : ((1 : ℝ) / 2) ^ (j₀ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hinv : 0 ≤ (H₀ n)⁻¹ := inv_nonneg.mpr (by linarith [hH₀_ge n])
      nlinarith
    have hlt := hN₀ (n + N₀) (Nat.le_add_left N₀ n) (s₀ n) ⟨hge, hs_hi⟩ (center₀ n)
    have hge' := hcenter₀ n
    linarith
  have hroot₁ : ∀ n, η * (Real.pi * (H₀ n) ^ 2) ≤
      MeasureTheory.volume.real (badSet (H₀ n) δ (c₁C n) (s₀ n) ∩ Metric.ball (0 : ℂ) (H₀ n)) := fun n => by
    have hpos : 0 < Real.pi * (H₀ n) ^ 2 := by
      have hHn : 0 < H₀ n := by linarith [hH₀_ge n]
      positivity
    have hf := hcenter₀ n
    rw [← volume_bad_ball_translate (H₀ n) ((H₀ n) ^ ((1 : ℝ) / 10)) δ (s₀ n) (c₀ n) (center₀ n)] at hf
    have hset : Metric.ball (0 : ℂ) (H₀ n) ∩
        {x : ℂ | ∃ col : Fin 3,
          diskAvg ((H₀ n) ^ ((1 : ℝ) / 10))
            (fun z => rampL δ (diskAvg (s₀ n) (colorInd (c₁C n) col) z)) x ≤ 2 / 5} =
        badSet (H₀ n) δ (c₁C n) (s₀ n) ∩ Metric.ball (0 : ℂ) (H₀ n) := Set.inter_comm _ _
    rw [hset, ← Measure.real_def] at hf
    have hmul := mul_le_mul_of_nonneg_right hf hpos.le
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne'] at hmul
    exact hmul
  have hearlier₁ : ∀ n (j : ℕ), s₀ n < (H₀ n) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(j : ℤ)) →
      ∀ x₀ : ℂ, MeasureTheory.volume.real
        (badSet (H₀ n) δ (c₁C n) ((H₀ n) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(j : ℤ))) ∩ Metric.ball x₀ (H₀ n)) ≤
        η * (Real.pi * (H₀ n) ^ 2) := fun n j hlt x₀ => by
    have hHn : 0 < H₀ n := by linarith [hH₀_ge n]
    have hrad_eq : (H₀ n) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(j : ℤ)) = (H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j := by
      rw [Real.rpow_neg_one, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hj_lt : j < j₀ n := by
      by_contra hge; push Not at hge
      have hpow : ((1 : ℝ) / 2) ^ j ≤ ((1 : ℝ) / 2) ^ (j₀ n) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      have hle : (H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j ≤ s₀ n :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hHn.le)
      rw [hrad_eq] at hlt
      exact not_lt_of_ge hle hlt
    have hmin := hj₀_min n j hj_lt (x₀ + center₀ n)
    have hpos : 0 < Real.pi * (H₀ n) ^ 2 := by positivity
    -- Translate `c₁` back to `c₀` by shifting `x₀ ↦ x₀ + center₀ n`.
    have hvol_eq : MeasureTheory.volume
        (badSet (H₀ n) δ (c₁C n) ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j) ∩ Metric.ball x₀ (H₀ n)) =
        MeasureTheory.volume
        (Metric.ball (x₀ + center₀ n) (H₀ n) ∩
          {x : ℂ | ∃ col : Fin 3,
            diskAvg ((H₀ n) ^ ((1 : ℝ) / 10))
              (fun z => rampL δ (diskAvg ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j)
                (colorInd (toComplexColouring (c₀ n)) col) z)) x ≤ 2 / 5}) := by
      rw [Set.inter_comm]
      have htr : translateColouring (c₀ n) (x₀ + center₀ n) =
          translateColouring (c₁ n) x₀ := by
        ext p; simp [translateColouring, c₁, add_assoc]
      have h1 := volume_bad_ball_translate (H₀ n) ((H₀ n) ^ ((1 : ℝ) / 10)) δ
        ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j) (c₁ n) x₀
      have h2 := volume_bad_ball_translate (H₀ n) ((H₀ n) ^ ((1 : ℝ) / 10)) δ
        ((H₀ n)⁻¹ * ((1 : ℝ) / 2) ^ j) (c₀ n) (x₀ + center₀ n)
      rw [htr] at h2
      exact h1.symm.trans h2
    rw [hrad_eq, Measure.real_def, hvol_eq]
    have hmul := mul_le_mul_of_nonneg_right hmin.le hpos.le
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne'] at hmul
    exact hmul
  -- First diagonal gap selection: choose `β ∈ (1/4, 1/2)` and subsequence `φ₁`.
  let J : Set ℝ := Set.range (fun z : ℤ => (z : ℝ))
  have hJ : J.Countable := Set.countable_range _
  let F₁ : ℕ → ℕ → Graham.TorusFourier.T2 → ℝ := fun k n x =>
    Graham.Periodization.periodize (1000 * H₀ n) (40 * H₀ n)
      (colorInd (c₁C n) ⟨k % 3, Nat.mod_lt k (by omega)⟩) x
  obtain ⟨φ₁, β_gap, hφ₁_mono, hβ_gap, _, hgap₁⟩ :=
    exists_torus_gap_exponent (L := fun n => 1000 * H₀ n) (s0 := s₀) (H := H₀)
      hH₀_tendsto (fun n => by linarith [hH₀_ge n]) hs₀_pos
      F₁
      (fun k n => Graham.Periodization.periodize_measurable (colorInd_measurable (hc₁C_meas n) _))
      (fun k n x => Graham.Periodization.periodize_mem_Icc (colorInd_mem_Icc (c₁C n) _) x)
      hJ (show (-(1 : ℝ) / 2) < -(1 : ℝ) / 4 by norm_num)
  let β : ℝ := -β_gap
  have hβ_mem : β ∈ Ioo ((1 : ℝ) / 4) (1 / 2) := by
    dsimp only [β]; constructor <;> linarith [hβ_gap.1, hβ_gap.2]
  let H₁ : ℕ → ℝ := fun n => H₀ (φ₁ n)
  let s₁ : ℕ → ℝ := fun n => s₀ (φ₁ n)
  let c₂ : ℕ → Graham.Colouring ℝ := fun n => c₁ (φ₁ n)
  let c₂C : ℕ → ℂ → Fin 3 := fun n => c₁C (φ₁ n)
  have hH₁_tendsto : Tendsto H₁ atTop atTop := hH₀_tendsto.comp hφ₁_mono.tendsto_atTop
  have hH₁_ge : ∀ n, 100 ≤ H₁ n := fun n => hH₀_ge (φ₁ n)
  have hc₂_meas : ∀ n, Measurable (c₂ n) := fun n => hc₁_meas (φ₁ n)
  have hc₂C_meas : ∀ n, Measurable (c₂C n) := fun n => hc₁C_meas (φ₁ n)
  have hnull₂ : ∀ n, MeasureTheory.volume (monoComplex (H₁ n) (c₂ n)) = 0 := fun n => hnull₁ (φ₁ n)
  have hs₁_pos : ∀ n, 0 < s₁ n := fun n => hs₀_pos (φ₁ n)
  have hs₁_lt : ∀ n, s₁ n < (H₁ n) ^ (-(5 : ℝ)) := fun n => hs₀_lt (φ₁ n)
  -- Eq. (10) on `B(0, 30 H₁ n)` for `j ∈ {0, 1, 2}` and `col : Fin 3`.
  have heq10 : ∀ (j col : Fin 3),
      Tendsto (fun n =>
        (1 / (Real.pi * (30 * H₁ n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (30 * H₁ n),
              Phi (pStage (H₁ n) (s₁ n) β (c₂C n) j.1 col z)
                  (pStage (H₁ n) (s₁ n) β (c₂C n) j.1 col (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (pStage (H₁ n) (s₁ n) β (c₂C n) (j.1 + 1) col
                    (z + Complex.I * (H₁ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        atTop (𝓝 0) := fun j col => by
    have hd_eq : ∀ (n m : ℕ), s₁ n * (H₁ n) ^ (β_gap + (m : ℝ)) = stageD (H₁ n) (s₁ n) β m := fun n m => by
      have hHn : 0 < H₁ n := by linarith [hH₁_ge n]
      unfold stageD
      rw [Real.rpow_add hHn, Real.rpow_natCast]
      dsimp only [β]
      rw [neg_neg]
      ring
    have hd_gap : ∀ (m : ℕ) (K : ℝ), 1 < K →
        Tendsto (fun n => annulusEnergy (1000 * H₁ n) (stageD (H₁ n) (s₁ n) β m) K
          (Graham.Periodization.periodize (1000 * H₁ n) (40 * H₁ n) (colorInd (c₂C n) col)))
          atTop (𝓝 0) := fun m K hK => by
      have hmod : (⟨col.1 % 3, Nat.mod_lt col.1 (by omega)⟩ : Fin 3) = col := by
        ext; exact Nat.mod_eq_of_lt col.2
      have hF₁_eq : ∀ n, F₁ col.1 (φ₁ n) =
          Graham.Periodization.periodize (1000 * H₁ n) (40 * H₁ n) (colorInd (c₂C n) col) := fun n => by
        ext x; dsimp only [F₁]; rw [hmod]
      have hm_mem : ((m : ℕ) : ℝ) ∈ J := ⟨(m : ℤ), by simp⟩
      have hg := hgap₁ col.1 (m : ℝ) hm_mem K hK
      dsimp only [H₁, s₁, c₂C] at hF₁_eq hd_eq ⊢
      simpa only [hF₁_eq, hd_eq] using hg
    have hd_succ : ∀ n, H₁ n * stageD (H₁ n) (s₁ n) β j.1 = stageD (H₁ n) (s₁ n) β (j.1 + 1) := fun n => by
      unfold stageD; rw [pow_succ']; ring
    have hd_le : ∀ n, stageD (H₁ n) (s₁ n) β j.1 ≤ (H₁ n) ^ (-(1 : ℝ) / 5) := fun n => by
      have hHn : 0 < H₁ n := by linarith [hH₁_ge n]
      have hHn1 : 1 ≤ H₁ n := by linarith [hH₁_ge n]
      unfold stageD
      have hj_le : (H₁ n) ^ j.1 ≤ (H₁ n) ^ (2 : ℕ) :=
        pow_le_pow_right₀ hHn1 (by omega : j.1 ≤ 2)
      have hβ_le : (H₁ n) ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hHn1 (by linarith [hβ_mem.1])
      have hs_le : s₁ n * (H₁ n) ^ (-β) ≤ (H₁ n) ^ (-(5 : ℝ)) := by
        have h1 : s₁ n * (H₁ n) ^ (-β) ≤ s₁ n * 1 :=
          mul_le_mul_of_nonneg_left hβ_le (hs₁_pos n).le
        linarith [hs₁_lt n]
      calc (H₁ n) ^ j.1 * (s₁ n * (H₁ n) ^ (-β))
          ≤ (H₁ n) ^ (2 : ℕ) * (H₁ n) ^ (-(5 : ℝ)) :=
            mul_le_mul hj_le hs_le (mul_nonneg (hs₁_pos n).le (Real.rpow_nonneg hHn.le _)) (by positivity)
        _ = (H₁ n) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hHn]; congr 1; norm_num
        _ ≤ (H₁ n) ^ (-(1 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_exponent_le hHn1 (by norm_num)
    have h0_tendsto : Tendsto (fun n =>
        (1 / (Real.pi * (40 * H₁ n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (40 * H₁ n),
              Phi (colorInd (c₂C n) col z)
                  (colorInd (c₂C n) col (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (colorInd (c₂C n) col
                    (z + Complex.I * (H₁ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        atTop (𝓝 0) := by
      have hzero : ∀ n,
          (1 / (Real.pi * (40 * H₁ n) ^ 2)) * (1 / (2 * Real.pi)) *
            ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ∫ z in Metric.ball (0 : ℂ) (40 * H₁ n),
                Phi (colorInd (c₂C n) col z)
                    (colorInd (c₂C n) col (z + Complex.exp (Complex.I * (θ : ℂ))))
                    (colorInd (c₂C n) col
                      (z + Complex.I * (H₁ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 :=
        fun n => phi_colorInd_Ioo_eq_zero (by linarith [hH₁_ge n]) (hc₂_meas n) (hnull₂ n) col
      simp_rw [hzero]; exact tendsto_const_nhds
    have hsm := hLS (R_in := 30) (R_trunc := 40) (by norm_num) (by norm_num) (by norm_num)
      hH₁_tendsto (fun n => by linarith [hH₁_ge n])
      (fun n => by
        unfold stageD
        have hHn : 0 < H₁ n := by linarith [hH₁_ge n]
        have hs1 : 0 < s₁ n := hs₁_pos n
        positivity) hd_le
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_measurable (hc₂C_meas n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (fun n => colorInd_mem_Icc (c₂C n) col)
      (hd_gap j.1) (hd_gap j.1)
      (fun K hK => by
        have h := hd_gap (j.1 + 1) K hK
        simp_rw [← hd_succ] at h
        exact h)
      h0_tendsto
    simp_rw [hd_succ] at hsm
    exact hsm
  -- Second diagonal gap selection: with `β` fixed, choose `γ ∈ (1/3, 1/2)` and subsequence `φ₂`.
  let rampOf : Fin 3 → ℝ → ℝ := fun r =>
    match r with
    | ⟨0, _⟩ => rampL δ
    | ⟨1, _⟩ => rampG δ
    | ⟨2, _⟩ => rampE δ
  have hrampOf_meas : ∀ r : Fin 3, Measurable (rampOf r) := fun r => by
    fin_cases r
    · exact (rampL_continuous δ).measurable
    · exact (rampG_continuous δ).measurable
    · exact (rampE_continuous δ).measurable
  have hrampOf_01 : ∀ r u, rampOf r u ∈ Icc (0 : ℝ) 1 := fun r u => by
    fin_cases r
    · exact rampL_mem_Icc δ u
    · exact rampG_mem_Icc δ u
    · exact rampE_mem_Icc δ u
  let Tag₂ := Fin 3 × Fin 4 × Fin 3
  have : Nonempty Tag₂ := ⟨(0, 0, 0)⟩
  obtain ⟨enum₂, henum₂⟩ := exists_surjective_nat Tag₂
  let F₂ : ℕ → ℕ → Graham.TorusFourier.T2 → ℝ := fun t n x =>
    let (rk, j, col) := enum₂ t
    Graham.Periodization.periodize (1000 * H₁ n) (20 * H₁ n)
      (fun z => rampOf rk (pStage (H₁ n) (s₁ n) β (c₂C n) j.1 col z)) x
  obtain ⟨φ₂, γ_gap, hφ₂_mono, hγ_gap, _, hgap₂⟩ :=
    exists_torus_gap_exponent (L := fun n => 1000 * H₁ n) (s0 := H₁) (H := H₁)
      hH₁_tendsto (fun n => by linarith [hH₁_ge n]) (fun n => by linarith [hH₁_ge n])
      F₂
      (fun t n => by
        dsimp only [F₂]
        exact Graham.Periodization.periodize_measurable
          ((hrampOf_meas _).comp (diskAvg_measurable (colorInd_measurable (hc₂C_meas n) _))))
      (fun t n x => by
        dsimp only [F₂]
        exact Graham.Periodization.periodize_mem_Icc (fun z => hrampOf_01 _ _) x)
      hJ (show (-(1 : ℝ) / 2) < -(1 : ℝ) / 3 by norm_num)
  let γ : ℝ := -γ_gap
  have hγ_mem : γ ∈ Ioo ((1 : ℝ) / 3) (1 / 2) := by
    dsimp only [γ]; constructor <;> linarith [hγ_gap.1, hγ_gap.2]
  let H₂ : ℕ → ℝ := fun n => H₁ (φ₂ n)
  let s₂ : ℕ → ℝ := fun n => s₁ (φ₂ n)
  let c₃C : ℕ → ℂ → Fin 3 := fun n => c₂C (φ₂ n)
  have hH₂_tendsto : Tendsto H₂ atTop atTop := hH₁_tendsto.comp hφ₂_mono.tendsto_atTop
  have hH₂_ge : ∀ n, 100 ≤ H₂ n := fun n => hH₁_ge (φ₂ n)
  have hc₃C_meas : ∀ n, Measurable (c₃C n) := fun n => hc₂C_meas (φ₂ n)
  have hramp_gap : ∀ (rk : Fin 3) (j : Fin 4) (col : Fin 3) (z_exp : ℤ) (K : ℝ), 1 < K →
      Tendsto (fun n => annulusEnergy (1000 * H₂ n) (H₂ n * (H₂ n) ^ (γ_gap + (z_exp : ℝ))) K
        (Graham.Periodization.periodize (1000 * H₂ n) (20 * H₂ n)
          (fun z => rampOf rk (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z))))
        atTop (𝓝 0) := fun rk j col z_exp K hK => by
    obtain ⟨t, ht⟩ := henum₂ (rk, j, col)
    have hF₂_eq : ∀ n, F₂ t (φ₂ n) =
        Graham.Periodization.periodize (1000 * H₂ n) (20 * H₂ n)
          (fun z => rampOf rk (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z)) := fun n => by
      ext x; dsimp only [F₂]; rw [ht]
    simpa only [hF₂_eq] using hgap₂ t (z_exp : ℝ) ⟨z_exp, rfl⟩ K hK
  have ha_eq : ∀ n, H₂ n * (H₂ n) ^ (γ_gap + ((-1 : ℤ) : ℝ)) = stageA (H₂ n) γ := fun n => by
    have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
    unfold stageA
    calc H₂ n * (H₂ n) ^ (γ_gap + ((-1 : ℤ) : ℝ))
        = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (γ_gap + ((-1 : ℤ) : ℝ)) := by rw [Real.rpow_one]
      _ = (H₂ n) ^ (1 + (γ_gap + ((-1 : ℤ) : ℝ))) := (Real.rpow_add hHn _ _).symm
      _ = (H₂ n) ^ (-γ) := by congr 1; dsimp only [γ]; norm_num
  have hHa_eq : ∀ (n : ℕ) (j : Fin 3),
      H₂ n * stageA (H₂ n) γ = stageRad (H₂ n) γ (j.1 + 1) := fun n j => by
    have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
    have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    unfold stageA stageRad
    simp only [hne, ↓reduceIte]
    calc H₂ n * (H₂ n) ^ (-γ)
        = (H₂ n) ^ (1 : ℝ) * (H₂ n) ^ (-γ) := by rw [Real.rpow_one]
      _ = (H₂ n) ^ (1 + -γ) := (Real.rpow_add hHn _ _).symm
      _ = (H₂ n) ^ (1 - γ) := by rw [sub_eq_add_neg]
  have hHa_eq0 : ∀ n, H₂ n * (H₂ n) ^ (γ_gap + ((0 : ℤ) : ℝ)) = H₂ n * stageA (H₂ n) γ := fun n => by
    unfold stageA
    dsimp only [γ]
    congr 2; simp
  have ha_le : ∀ n, stageA (H₂ n) γ ≤ (H₂ n) ^ (-(1 : ℝ) / 5) := fun n => by
    unfold stageA
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hH₂_ge n]) (by linarith [hγ_mem.1])
  have hd_pos2 : ∀ (n m : ℕ), 0 < stageD (H₂ n) (s₂ n) β m := fun n m => by
    unfold stageD
    have hHn : 0 < H₂ n := by linarith [hH₂_ge n]
    have hs2 : 0 < s₂ n := hs₁_pos (φ₂ n)
    positivity
  have heq10_20 : ∀ (j col : Fin 3),
      Tendsto (fun n =>
        (1 / (Real.pi * (20 * H₂ n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (20 * H₂ n),
              Phi (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z)
                  (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (pStage (H₂ n) (s₂ n) β (c₃C n) (j.1 + 1) col
                    (z + Complex.I * (H₂ n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        atTop (𝓝 0) := fun j col => by
    have hsub := (heq10 j col).comp hφ₂_mono.tendsto_atTop
    exact local_phi_shrink_ball (R₁ := 20) (R₂ := 30) (by norm_num) (by norm_num)
      (fun n => by linarith [hH₂_ge n])
      (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
      (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
      (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
      (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
        (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
      (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
        (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
      (fun n z => diskAvg_mem_Icc (hd_pos2 n (j.1 + 1))
        (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
      hsub
  exact ⟨{
    hη := ⟨hη0, by linarith⟩
    δ := δ
    β := β
    γ := γ
    hδ := hδ_mem
    hβ := hβ_mem
    hγ := hγ_mem
    H := H₂
    s := s₂
    c := c₃C
    hH_tendsto := hH₂_tendsto
    hH_ge := hH₂_ge
    hc_meas := hc₃C_meas
    hs_pos := fun n => hs₁_pos (φ₂ n)
    hs_lt := fun n => hs₁_lt (φ₂ n)
    hroot_bad := fun n => hroot₁ (φ₁ (φ₂ n))
    hearlier_sparse := fun n => hearlier₁ (φ₁ (φ₂ n))
    heq12_ggl := fun j col => by
      have hmask20 := local_phi_mask_transfer (R := 20) (by norm_num)
        (fun n => by linarith [hH₂_ge n])
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (fun n z => diskAvg_mem_Icc (hd_pos2 n (j.1 + 1))
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (rampG_continuous δ) (rampG_continuous δ) (rampL_continuous δ)
        (rampG_mem_Icc δ) (rampG_mem_Icc δ) (rampL_mem_Icc δ)
        (fun a b c ha hb hc h0 => Phi_ramp_ggl hδ_mem.1 (by linarith [hδ_mem.2]) ha.1 hb.1 hc.1 h0)
        (heq10_20 j col)
      have hsm := hLS (R_in := 10) (R_trunc := 20) (by norm_num) (by norm_num) (by norm_num)
        (r := fun n => stageA (H₂ n) γ)
        hH₂_tendsto (fun n => by linarith [hH₂_ge n])
        (fun n => Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _) ha_le
        (f₁ := fun n z => rampG δ (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z))
        (f₂ := fun n z => rampG δ (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z))
        (f₃ := fun n z => rampL δ (pStage (H₂ n) (s₂ n) β (c₃C n) (j.1 + 1) col z))
        (fun n => (rampG_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n => (rampG_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n => (rampL_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n z => rampG_mem_Icc δ _) (fun n z => rampG_mem_Icc δ _) (fun n z => rampL_mem_Icc δ _)
        (fun K hK => by
          have h := hramp_gap 1 ⟨j.1, by omega⟩ col (-1) K hK
          simp_rw [ha_eq] at h; exact h)
        (fun K hK => by
          have h := hramp_gap 1 ⟨j.1, by omega⟩ col (-1) K hK
          simp_rw [ha_eq] at h; exact h)
        (fun K hK => by
          have h := hramp_gap 0 ⟨j.1 + 1, by omega⟩ col 0 K hK
          simp_rw [hHa_eq0] at h; exact h)
        hmask20
      simp_rw [fun n => hHa_eq n j] at hsm
      exact hsm
    heq12_ell := fun j col => by
      have hmask20 := local_phi_mask_transfer (R := 20) (by norm_num)
        (fun n => by linarith [hH₂_ge n])
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n => diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col))
        (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (fun n z => diskAvg_mem_Icc (hd_pos2 n j.1)
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (fun n z => diskAvg_mem_Icc (hd_pos2 n (j.1 + 1))
          (colorInd_measurable (hc₃C_meas n) col) (colorInd_mem_Icc (c₃C n) col) z)
        (rampE_continuous δ) (rampL_continuous δ) (rampL_continuous δ)
        (rampE_mem_Icc δ) (rampL_mem_Icc δ) (rampL_mem_Icc δ)
        (fun a b c ha hb hc h0 => Phi_ramp_ell hδ_mem.1 (by linarith [hδ_mem.2]) ha.1 hb.1 hc.1 h0)
        (heq10_20 j col)
      have hsm := hLS (R_in := 10) (R_trunc := 20) (by norm_num) (by norm_num) (by norm_num)
        (r := fun n => stageA (H₂ n) γ)
        hH₂_tendsto (fun n => by linarith [hH₂_ge n])
        (fun n => Real.rpow_pos_of_pos (by linarith [hH₂_ge n]) _) ha_le
        (f₁ := fun n z => rampE δ (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z))
        (f₂ := fun n z => rampL δ (pStage (H₂ n) (s₂ n) β (c₃C n) j.1 col z))
        (f₃ := fun n z => rampL δ (pStage (H₂ n) (s₂ n) β (c₃C n) (j.1 + 1) col z))
        (fun n => (rampE_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n => (rampL_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n => (rampL_continuous δ).measurable.comp (diskAvg_measurable (colorInd_measurable (hc₃C_meas n) col)))
        (fun n z => rampE_mem_Icc δ _) (fun n z => rampL_mem_Icc δ _) (fun n z => rampL_mem_Icc δ _)
        (fun K hK => by
          have h := hramp_gap 2 ⟨j.1, by omega⟩ col (-1) K hK
          simp_rw [ha_eq] at h; exact h)
        (fun K hK => by
          have h := hramp_gap 0 ⟨j.1, by omega⟩ col (-1) K hK
          simp_rw [ha_eq] at h; exact h)
        (fun K hK => by
          have h := hramp_gap 0 ⟨j.1 + 1, by omega⟩ col 0 K hK
          simp_rw [hHa_eq0] at h; exact h)
        hmask20
      simp_rw [fun n => hHa_eq n j] at hsm
      exact hsm }⟩

/-- Full proof of `Graham.Inputs.measurable` from `LocalSmoothingProp`. -/
theorem inputs_measurable_of_local_smoothing (hLS : LocalSmoothingProp) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      ∀ b : Graham.Colouring ℝ, Graham.regular b → ¬Graham.Null (Graham.mono h b) := by
  refine exists_threshold_of_no_counterexample_seq
    (fun h => ∀ b : Graham.Colouring ℝ, Graham.regular b → ¬Graham.Null (Graham.mono h b)) ?_
  rintro ⟨H, hH_gt, hfail⟩
  push Not at hfail
  choose c hc_reg hc_null using hfail
  -- Shift by `100` so `H (n + 100) ≥ 100` for all `n`.
  let H' : ℕ → ℝ := fun n => H (n + 100)
  let c' : ℕ → Graham.Colouring ℝ := fun n => c (n + 100)
  have hH'_tendsto : Tendsto H' atTop atTop :=
    tendsto_atTop_mono (fun n => (hH_gt (n + 100)).le)
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 100)).atTop_add tendsto_const_nhds)
  have hH'_ge : ∀ n, 100 ≤ H' n := fun n => by
    have := hH_gt (n + 100)
    have hnat : (100 : ℝ) ≤ ((n + 100 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 100 n
    linarith
  have hc'_meas : ∀ n, Measurable (c' n) := fun n => (regular_iff_measurable (c' n)).mp (hc_reg (n + 100))
  have hnull' : ∀ n, MeasureTheory.volume (monoComplex (H' n) (c' n)) = 0 := fun n =>
    (mono_null_iff_complex_null (H' n) (c' n)).mp (hc_null (n + 100))
  have hfam : ∀ m : ℕ, Nonempty (PathStageSeq (1 / (10 * ((m : ℝ) + 1)))) := fun m =>
    build_path_stage_seq hLS hH'_tendsto hH'_ge hc'_meas hnull'
      (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith)
  exact contradiction_of_stage_seq_family (fun m => Classical.choice (hfam m))

/-- Discharge `LocalSmoothingProp` from `TorusSmoothing.local_smoothing_seq` under
`Graham.ArcOverlap.ChristIliopoulouThm1_5`. -/
theorem localSmoothingProp_of_CI (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5) :
    LocalSmoothingProp := by
  intro R_in R_trunc hRin hgap hRtrunc H r hH_top hH2 hr_pos hr_le
    f₁ f₂ f₃ hf₁ hf₂ hf₃ hf₁01 hf₂01 hf₃01 hgap₁ hgap₂ hgap₃ hPhi_in
  have hPhi_in' : Tendsto (fun n =>
      (1 / (Real.pi * (R_trunc * H n) ^ 2)) *
        ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (R_trunc * H n),
            Phi (f₁ n z)
                (f₂ n (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ n (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0) := by
    simpa only [mul_assoc] using hPhi_in
  have hres := Graham.TorusSmoothing.local_smoothing_seq hCI hRin hgap hRtrunc
    hH2 hH_top hr_pos hr_le
    hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01
    (closed_annulus_tendsto_zero_of_open
      (fun n => Graham.Periodization.periodize_measurable (hf₁ n))
      (fun n x => Graham.Periodization.periodize_mem_Icc (hf₁01 n) x) hgap₁)
    (closed_annulus_tendsto_zero_of_open
      (fun n => Graham.Periodization.periodize_measurable (hf₂ n))
      (fun n x => Graham.Periodization.periodize_mem_Icc (hf₂01 n) x) hgap₂)
    (closed_annulus_tendsto_zero_of_open
      (fun n => Graham.Periodization.periodize_measurable (hf₃ n))
      (fun n x => Graham.Periodization.periodize_mem_Icc (hf₃01 n) x) hgap₃)
    hPhi_in'
  simpa only [mul_assoc] using hres

/-- Main theorem: `Graham.Inputs.measurable` over `ℝ`, conditional explicitly on
`Graham.ArcOverlap.ChristIliopoulouThm1_5` (Theorem 1.5 of Christ–Iliopoulou). -/
theorem inputs_measurable (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h →
      ∀ b : Graham.Colouring ℝ, Graham.regular b → ¬Graham.Null (Graham.mono h b) :=
  inputs_measurable_of_local_smoothing (localSmoothingProp_of_CI hCI)

/-- Type-level confirmation that `inputs_measurable hCI` directly discharges `Graham.Inputs.measurable`. -/
theorem inputs_of_transfer (hCI : Graham.ArcOverlap.ChristIliopoulouThm1_5)
    (htransfer : ∀ h : ℝ, 1 < h → ∀ c : Graham.Colouring ℝ, Graham.avoids h c →
      ∃ b : Graham.Colouring ℝ, Graham.regular b ∧ Graham.Null (Graham.mono h b)) :
    Graham.Inputs ℝ :=
  { measurable := inputs_measurable hCI
    transfer := htransfer }

#print axioms initial_scale_uniform_bound
#print axioms build_path_stage_seq
#print axioms inputs_measurable_of_local_smoothing
#print axioms localSmoothingProp_of_CI
#print axioms inputs_measurable
#print axioms inputs_of_transfer

end Graham.MeasurableObstruction
