import Periodization
import DiskAvg
import PathLimit
import Spindle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Three-Stage One-Path Experiment, Finite-`H` Bounds, and Diagonal Contradiction

Formalizes Appendix B:

1. **Stage definitions & `PathStageSeq`**:
   - Scales `stageD`, `stageRad`, `stageA`, stage averages `pStage`, `qStage`, `mStage`,
     vertex weights `hWeight`, `mWeight`, `nWeight`, and bad sets `badSetCol`, `badSet`.
   - `PathStageSeq η`: input hypothesis bundle capturing first-exceptional-scale selection
     and Eq. (12) smoothed `Φ`-vanishing along a sequence `(H n, s n, c n)`.
2. **Spindle geometry & rotational invariance**:
   - Unit edge lengths (`spindleEdge_unit`), vertex norm bound `≤ 2`, and step vector
     norm bounds `H / 2 ≤ ‖stepVec H e‖ ≤ 2 * H` for `H ≥ 100`.
   - Rotational shift invariance of `∫ θ in Ioo 0 (2π)` under multiplication by any unit
     complex number.
3. **One-path three-stage probability space**:
   - Product probability law `pathMeasure` on `PathOmega = ℂ × (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)`
     with root uniform on an exact-measure subset `R_set ⊆ badSetCol c0 ∩ B(0, H)` of measure
     `(η / 3) π H²` and independent stage offsets `(y_j, θ_j) ~ Unif(B(0, D_j)) × Unif(0, 2π)`.
   - Pushforward `μ_n : ProbabilityMeasure PathSpace` and scalar means `M_n, Q_n`.
   - All 9 quantitative finite-`H` bounds:
     (1) root badness via `DiskAvg.diskAvg_rampL_scale_comparison`,
     (2–3) `Φ`-edge constraints via bounded-density transport `(300 / η)` and `heq12_ggl` / `heq12_ell`,
     (4) non-root `q`-deficit bound `(2/5) * C_bad * η^(1/5) + o(1)` via earlier dyadic scale
         selection + Eq. (11) + `Periodization.bad_set_circle_step_bound`,
     (5) exact pointwise `nWeight ≤ hWeight`,
     (6) mean comparison `|E[obsH] - M_n| ≤ o(1)` and `|E[obsM] - Q_n| ≤ o(1)` via
         `DiskAvg.diskAvg_comp_sub_le` + `DiskAvg.diskAvg_translate_sub_le`,
     (7) exact telescoping `E[obsQ 0] = Q_n (j+1)`,
     (8) exact simplex slack `Q_n j c + ∑_{b ≠ c} M_n j b ≥ 1`,
     (9) gap bound `E[obsH 0 - obsN] ≤ ∑ Q + 2 ∑ M - 3 + o(1)`.
4. **Diagonal `ApproxPathSeq` extraction & contradiction**:
   - `contradiction_of_stage_seq_family`: diagonalizes over `η_m = 1 / (10 * (m + 1))`,
     extracts a constant-root-colour subsequence by infinite pigeonhole on `Fin 3`,
     packages the result into `Graham.PathLimit.ApproxPathSeq`, and derives `False`
     via `Graham.PathLimit.ApproxPathSeq.contradiction`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal

namespace Graham.PathExperiment

open Graham.PathLimit (Phi Phi_continuous Phi_nonneg Phi_eq_zero_iff
  clamp clamp_mem_Icc clamp_continuous rampL rampG rampE
  rampL_mem_Icc rampG_mem_Icc rampE_mem_Icc ramp_slack_nonneg ramp_gap_le
  UnitI spindleEdge StageObs PathSpace obsH obsN obsM obsQ
  obsH_mem obsN_mem obsM_mem obsQ_mem
  continuous_obsH continuous_obsN continuous_obsM continuous_obsQ
  ApproxPathSeq)
open Graham.DiskAvg (diskAvg colorInd colorInd_measurable colorInd_mem_Icc colorInd_sum
  volume_ball_complex_toReal volume_ball_complex_eq_ofReal integrableOn_ball_of_bounded
  diskAvg_const diskAvg_mono diskAvg_nonneg diskAvg_le_const abs_diskAvg_le diskAvg_mem_Icc
  diskAvg_const_mul diskAvg_finsetSum diskAvg_measurable diskAvg_translate_sub_le
  diskAvg_comp_sub_le diskAvg_rampL_scale_comparison)
open Graham.Periodization (C_bad exists_subset_ball_measure_eq bad_set_circle_step_bound
  Phi_le_two measurable_Phi)

/-! ### 1. Stage definitions, elementary properties, and `PathStageSeq` -/

/-- Fine averaging radius `d_j = H^j * (s * H^(-β))` at stage `j`. -/
def stageD (H s β : ℝ) (j : ℕ) : ℝ := H ^ j * (s * H ^ (-β))

/-- Coarse averaging radius `D_0 = R = H^(1/10)`, `D_j = D = H^(1 - γ)` for `j ≥ 1`. -/
def stageRad (H γ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then H ^ ((1 : ℝ) / 10) else H ^ (1 - γ)

/-- Vertex-weight smoothing radius `a = H^(-γ)`. -/
def stageA (H γ : ℝ) : ℝ := H ^ (-γ)

/-- Colour density at scale `d_j`. -/
def pStage (H s β : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageD H s β j) (colorInd c col)

/-- Stage-`j` lower-ramp average `Q_j^col = P_{D_j}(l_δ ∘ p_{d_j}^col)`. -/
def qStage (H s β γ δ : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageRad H γ j) (fun z => rampL δ (pStage H s β c j col z))

/-- Stage-`j` middle-ramp average `M_j^col = P_{D_j}(g_δ ∘ p_{d_j}^col)`. -/
def mStage (H s β γ δ : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageRad H γ j) (fun z => rampG δ (pStage H s β c j col z))

/-- Smoothed vertex weight `h = P_a(g_δ ∘ p_{d_j}^col)`. -/
def hWeight (H s β γ δ : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageA H γ) (fun z => rampG δ (pStage H s β c j col z))

/-- Smoothed vertex weight `m = P_a(l_δ ∘ p_{d_j}^col)`. -/
def mWeight (H s β γ δ : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageA H γ) (fun z => rampL δ (pStage H s β c j col z))

/-- Smoothed vertex weight `n = P_a(e_δ ∘ p_{d_j}^col)`. -/
def nWeight (H s β γ δ : ℝ) (c : ℂ → Fin 3) (j : ℕ) (col : Fin 3) : ℂ → ℝ :=
  diskAvg (stageA H γ) (fun z => rampE δ (pStage H s β c j col z))

/-- Per-colour bad set at scale `r`. -/
def badSetCol (H δ : ℝ) (c : ℂ → Fin 3) (r : ℝ) (col : Fin 3) : Set ℂ :=
  {x : ℂ | diskAvg (H ^ ((1 : ℝ) / 10))
    (fun z => rampL δ (diskAvg r (colorInd c col) z)) x ≤ 2 / 5}

/-- Total bad set at scale `r`. -/
def badSet (H δ : ℝ) (c : ℂ → Fin 3) (r : ℝ) : Set ℂ :=
  {x : ℂ | ∃ col : Fin 3, diskAvg (H ^ ((1 : ℝ) / 10))
    (fun z => rampL δ (diskAvg r (colorInd c col) z)) x ≤ 2 / 5}

/-- Input hypothesis bundle for the three-stage one-path experiment at fixed `η ∈ (0, 1/2)`. -/
structure PathStageSeq (η : ℝ) where
  hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)
  δ : ℝ
  β : ℝ
  γ : ℝ
  hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 6)
  hβ : β ∈ Set.Ioo ((1 : ℝ) / 4) (1 / 2)
  hγ : γ ∈ Set.Ioo ((1 : ℝ) / 3) (1 / 2)
  H : ℕ → ℝ
  s : ℕ → ℝ
  c : ℕ → ℂ → Fin 3
  hH_tendsto : Filter.Tendsto H Filter.atTop Filter.atTop
  hH_ge : ∀ n, 100 ≤ H n
  hc_meas : ∀ n, Measurable (c n)
  hs_pos : ∀ n, 0 < s n
  hs_lt : ∀ n, s n < (H n) ^ (-(5 : ℝ))
  hroot_bad : ∀ n, η * (Real.pi * (H n) ^ 2) ≤
    MeasureTheory.volume.real (badSet (H n) δ (c n) (s n) ∩ Metric.ball (0 : ℂ) (H n))
  hearlier_sparse : ∀ n (j : ℕ), s n < (H n) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(j : ℤ)) →
    ∀ x₀ : ℂ, MeasureTheory.volume.real
      (badSet (H n) δ (c n) ((H n) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(j : ℤ))) ∩ Metric.ball x₀ (H n)) ≤
      η * (Real.pi * (H n) ^ 2)
  heq12_ggl : ∀ (j col : Fin 3),
    Filter.Tendsto (fun n =>
      (1 / (Real.pi * (10 * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (10 * H n),
            Phi
              (hWeight (H n) (s n) β γ δ (c n) j.1 col z)
              (hWeight (H n) (s n) β γ δ (c n) j.1 col (z + Complex.exp (Complex.I * (θ : ℂ))))
              (qStage (H n) (s n) β γ δ (c n) (j.1 + 1) col
                (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      Filter.atTop (nhds 0)
  heq12_ell : ∀ (j col : Fin 3),
    Filter.Tendsto (fun n =>
      (1 / (Real.pi * (10 * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (10 * H n),
            Phi
              (nWeight (H n) (s n) β γ δ (c n) j.1 col z)
              (mWeight (H n) (s n) β γ δ (c n) j.1 col (z + Complex.exp (Complex.I * (θ : ℂ))))
              (qStage (H n) (s n) β γ δ (c n) (j.1 + 1) col
                (z + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      Filter.atTop (nhds 0)

/-! #### Elementary measurability, positivity, linearity, and ramp lemmas -/

lemma stageD_pos {H s β : ℝ} (hH : 0 < H) (hs : 0 < s) (j : ℕ) :
    0 < stageD H s β j := by
  unfold stageD
  positivity

lemma stageRad_pos {H γ : ℝ} (hH : 0 < H) (j : ℕ) :
    0 < stageRad H γ j := by
  unfold stageRad
  split_ifs <;> positivity

lemma stageA_pos {H γ : ℝ} (hH : 0 < H) :
    0 < stageA H γ := by
  unfold stageA
  positivity

lemma stageRad_le_H {H γ : ℝ} (hH : 1 ≤ H) (hγ : 0 ≤ γ) (j : ℕ) :
    stageRad H γ j ≤ H := by
  unfold stageRad
  split_ifs
  · calc H ^ ((1 : ℝ) / 10) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
      _ = H := Real.rpow_one H
  · calc H ^ (1 - γ) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
      _ = H := Real.rpow_one H

lemma stageRad_ge_R {H γ : ℝ} (hH : 1 ≤ H) (hγ : γ ≤ 1 / 2) (j : ℕ) :
    H ^ ((1 : ℝ) / 10) ≤ stageRad H γ j := by
  unfold stageRad
  split_ifs
  · exact le_rfl
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)

lemma stageA_le_one {H γ : ℝ} (hH : 1 ≤ H) (hγ : 0 ≤ γ) :
    stageA H γ ≤ 1 := by
  unfold stageA
  calc H ^ (-γ) ≤ H ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
    _ = 1 := Real.rpow_zero H

lemma measurable_rampL (δ : ℝ) : Measurable (rampL δ) :=
  clamp_continuous.measurable.comp (measurable_id.div_const δ)

lemma measurable_rampG (δ : ℝ) : Measurable (rampG δ) :=
  clamp_continuous.measurable.comp ((measurable_id.sub measurable_const).div_const δ)

lemma measurable_rampE (δ : ℝ) : Measurable (rampE δ) :=
  clamp_continuous.measurable.comp ((measurable_id.sub measurable_const).div_const δ)

lemma pStage_measurable {H s β : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (pStage H s β c j col) :=
  diskAvg_measurable (colorInd_measurable hc col)

lemma qStage_measurable {H s β γ δ : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (qStage H s β γ δ c j col) :=
  diskAvg_measurable ((measurable_rampL δ).comp (pStage_measurable hc j col))

lemma mStage_measurable {H s β γ δ : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (mStage H s β γ δ c j col) :=
  diskAvg_measurable ((measurable_rampG δ).comp (pStage_measurable hc j col))

lemma hWeight_measurable {H s β γ δ : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (hWeight H s β γ δ c j col) :=
  diskAvg_measurable ((measurable_rampG δ).comp (pStage_measurable hc j col))

lemma mWeight_measurable {H s β γ δ : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (mWeight H s β γ δ c j col) :=
  diskAvg_measurable ((measurable_rampL δ).comp (pStage_measurable hc j col))

lemma nWeight_measurable {H s β γ δ : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) :
    Measurable (nWeight H s β γ δ c j col) :=
  diskAvg_measurable ((measurable_rampE δ).comp (pStage_measurable hc j col))

lemma qStage_mem_Icc {H s β γ δ : ℝ} (hH : 0 < H) {c : ℂ → Fin 3} (hc : Measurable c)
    (j : ℕ) (col : Fin 3) (x : ℂ) :
    qStage H s β γ δ c j col x ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (stageRad_pos hH j) ((measurable_rampL δ).comp (pStage_measurable hc j col))
    (fun _ => rampL_mem_Icc _ _) x

lemma mStage_mem_Icc {H s β γ δ : ℝ} (hH : 0 < H) {c : ℂ → Fin 3} (hc : Measurable c)
    (j : ℕ) (col : Fin 3) (x : ℂ) :
    mStage H s β γ δ c j col x ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (stageRad_pos hH j) ((measurable_rampG δ).comp (pStage_measurable hc j col))
    (fun _ => rampG_mem_Icc _ _) x

lemma hWeight_mem_Icc {H s β γ δ : ℝ} (hH : 0 < H) {c : ℂ → Fin 3} (hc : Measurable c)
    (j : ℕ) (col : Fin 3) (x : ℂ) :
    hWeight H s β γ δ c j col x ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (stageA_pos hH) ((measurable_rampG δ).comp (pStage_measurable hc j col))
    (fun _ => rampG_mem_Icc _ _) x

lemma mWeight_mem_Icc {H s β γ δ : ℝ} (hH : 0 < H) {c : ℂ → Fin 3} (hc : Measurable c)
    (j : ℕ) (col : Fin 3) (x : ℂ) :
    mWeight H s β γ δ c j col x ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (stageA_pos hH) ((measurable_rampL δ).comp (pStage_measurable hc j col))
    (fun _ => rampL_mem_Icc _ _) x

lemma nWeight_mem_Icc {H s β γ δ : ℝ} (hH : 0 < H) {c : ℂ → Fin 3} (hc : Measurable c)
    (j : ℕ) (col : Fin 3) (x : ℂ) :
    nWeight H s β γ δ c j col x ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (stageA_pos hH) ((measurable_rampE δ).comp (pStage_measurable hc j col))
    (fun _ => rampE_mem_Icc _ _) x

lemma measurableSet_badSetCol {H δ r : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (col : Fin 3) :
    MeasurableSet (badSetCol H δ c r col) := by
  unfold badSetCol
  exact measurableSet_le
    (diskAvg_measurable ((measurable_rampL δ).comp (diskAvg_measurable (colorInd_measurable hc col))))
    measurable_const

lemma badSet_eq_iUnion_badSetCol (H δ : ℝ) (c : ℂ → Fin 3) (r : ℝ) :
    badSet H δ c r = ⋃ col : Fin 3, badSetCol H δ c r col := by
  ext x; simp [badSet, badSetCol]

lemma measurableSet_badSet {H δ r : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) :
    MeasurableSet (badSet H δ c r) := by
  rw [badSet_eq_iUnion_badSetCol]
  exact MeasurableSet.iUnion (measurableSet_badSetCol hc)

lemma diskAvg_add {r M : ℝ} {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ z, |f z| ≤ M) (hgb : ∀ z, |g z| ≤ M) (x : ℂ) :
    diskAvg r (fun z => f z + g z) x = diskAvg r f x + diskAvg r g x := by
  simp only [DiskAvg.diskAvg_eq_integral_ball_center]
  rw [integral_add (integrableOn_ball_of_bounded hf hfb x r)
    (integrableOn_ball_of_bounded hg hgb x r), mul_add]

lemma diskAvg_sub {r M : ℝ} {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ z, |f z| ≤ M) (hgb : ∀ z, |g z| ≤ M) (x : ℂ) :
    diskAvg r (fun z => f z - g z) x = diskAvg r f x - diskAvg r g x := by
  simp only [DiskAvg.diskAvg_eq_integral_ball_center]
  rw [integral_sub (integrableOn_ball_of_bounded hf hfb x r)
    (integrableOn_ball_of_bounded hg hgb x r), mul_sub]

lemma abs_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

lemma rampE_le_rampG {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : ℝ) :
    rampE δ z ≤ rampG δ z := by
  unfold rampE rampG clamp
  have h1 : (z - (1 - δ)) / δ ≤ (z - (1 - δ) / 2) / δ := by
    apply div_le_div_of_nonneg_right _ hδ0.le
    linarith
  exact max_le_max_left 0 (min_le_min_left 1 h1)

lemma nWeight_le_hWeight {H s β γ δ : ℝ} (hH : 0 < H) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) (x : ℂ) :
    nWeight H s β γ δ c j col x ≤ hWeight H s β γ δ c j col x := by
  exact diskAvg_mono (stageA_pos hH)
    ((measurable_rampE δ).comp (pStage_measurable hc j col))
    ((measurable_rampG δ).comp (pStage_measurable hc j col))
    (fun z => abs_le_one_of_mem_Icc (rampE_mem_Icc _ _))
    (fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _))
    (fun z => rampE_le_rampG hδ0 hδ1 _) x

lemma pStage_sum_eq_one {H s β : ℝ} (hH : 0 < H) (hs : 0 < s)
    {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (z : ℂ) :
    ∑ col : Fin 3, pStage H s β c j col z = 1 := by
  unfold pStage
  rw [← diskAvg_finsetSum Finset.univ (M := 1)
    (fun col _ => colorInd_measurable hc col)
    (fun col _ w => abs_le_one_of_mem_Icc (colorInd_mem_Icc c col w)) z]
  simp only [colorInd_sum, diskAvg_const (stageD_pos hH hs j) 1 z]

lemma qStage_slack_pointwise {H s β γ δ : ℝ} (hH : 0 < H) (hs : 0 < s) (hδ0 : 0 < δ)
    {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) (x : ℂ) :
    1 ≤ qStage H s β γ δ c j col x + ∑ b ∈ Finset.univ.erase col, mStage H s β γ δ c j b x := by
  have hpt : ∀ z : ℂ, 1 ≤ rampL δ (pStage H s β c j col z) +
      ∑ b ∈ Finset.univ.erase col, rampG δ (pStage H s β c j b z) := by
    intro z
    have hsum := pStage_sum_eq_one (β := β) hH hs hc j z
    rw [Fin.sum_univ_three] at hsum
    fin_cases col
    · change 1 ≤ rampL δ (pStage H s β c j 0 z) +
          ∑ b ∈ Finset.univ.erase (0 : Fin 3), rampG δ (pStage H s β c j b z)
      have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]
      linarith [ramp_slack_nonneg hδ0 hsum]
    · change 1 ≤ rampL δ (pStage H s β c j 1 z) +
          ∑ b ∈ Finset.univ.erase (1 : Fin 3), rampG δ (pStage H s β c j b z)
      have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      rw [he, Finset.sum_pair (by decide)]
      have hsum' : pStage H s β c j 1 z + pStage H s β c j 0 z + pStage H s β c j 2 z = 1 := by
        linarith
      linarith [ramp_slack_nonneg hδ0 hsum']
    · change 1 ≤ rampL δ (pStage H s β c j 2 z) +
          ∑ b ∈ Finset.univ.erase (2 : Fin 3), rampG δ (pStage H s β c j b z)
      have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [he, Finset.sum_pair (by decide)]
      have hsum' : pStage H s β c j 2 z + pStage H s β c j 0 z + pStage H s β c j 1 z = 1 := by
        linarith
      linarith [ramp_slack_nonneg hδ0 hsum']
  have hD : 0 < stageRad H γ j := stageRad_pos hH j
  have hL_m : Measurable (fun z => rampL δ (pStage H s β c j col z)) :=
    (measurable_rampL δ).comp (pStage_measurable hc j col)
  have hG_m : ∀ b : Fin 3, Measurable (fun z => rampG δ (pStage H s β c j b z)) :=
    fun b => (measurable_rampG δ).comp (pStage_measurable hc j b)
  have hS_m : Measurable (fun z => ∑ b ∈ Finset.univ.erase col, rampG δ (pStage H s β c j b z)) :=
    Finset.measurable_sum _ (fun b _ => hG_m b)
  have hL_bd : ∀ z, |rampL δ (pStage H s β c j col z)| ≤ 3 := fun z =>
    (abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)).trans (by norm_num)
  have hS_bd : ∀ z, |∑ b ∈ Finset.univ.erase col, rampG δ (pStage H s β c j b z)| ≤ 3 := fun z => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => (rampG_mem_Icc _ _).1)]
    calc ∑ b ∈ Finset.univ.erase col, rampG δ (pStage H s β c j b z)
        ≤ ∑ _b ∈ Finset.univ.erase col, (1 : ℝ) := Finset.sum_le_sum fun b _ => (rampG_mem_Icc _ _).2
      _ ≤ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (Finset.univ.erase col).card ≤ 3 := by
            calc (Finset.univ.erase col).card ≤ (Finset.univ : Finset (Fin 3)).card :=
                  Finset.card_le_card (Finset.erase_subset col Finset.univ)
              _ = 3 := by decide
          exact_mod_cast this
  have hmono := diskAvg_mono hD (M := 6)
    (f := fun _ => (1 : ℝ))
    (g := fun z => rampL δ (pStage H s β c j col z) +
      ∑ b ∈ Finset.univ.erase col, rampG δ (pStage H s β c j b z))
    measurable_const (hL_m.add hS_m)
    (fun _ => by norm_num)
    (fun z => (abs_add_le _ _).trans (by linarith [hL_bd z, hS_bd z]))
    hpt x
  rw [diskAvg_const hD 1 x, diskAvg_add (M := 3) hL_m hS_m hL_bd hS_bd x,
    diskAvg_finsetSum (Finset.univ.erase col) (M := 1)
      (fun b _ => hG_m b) (fun b _ z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _)) x] at hmono
  exact hmono

lemma ramp_gap_total_pointwise {H s β γ δ : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hδ0 : 0 < δ) (hδ6 : 6 * δ < 1)
    {c : ℂ → Fin 3} (hc : Measurable c) (j : ℕ) (col : Fin 3) (x : ℂ) :
    diskAvg (stageRad H γ j)
      (fun z => rampG δ (pStage H s β c j col z) - rampE δ (pStage H s β c j col z)) x ≤
      qStage H s β γ δ c j 0 x + qStage H s β γ δ c j 1 x + qStage H s β γ δ c j 2 x +
      2 * (mStage H s β γ δ c j 0 x + mStage H s β γ δ c j 1 x + mStage H s β γ δ c j 2 x) - 3 := by
  let L0 : ℂ → ℝ := fun z => rampL δ (pStage H s β c j 0 z)
  let L1 : ℂ → ℝ := fun z => rampL δ (pStage H s β c j 1 z)
  let L2 : ℂ → ℝ := fun z => rampL δ (pStage H s β c j 2 z)
  let G0 : ℂ → ℝ := fun z => rampG δ (pStage H s β c j 0 z)
  let G1 : ℂ → ℝ := fun z => rampG δ (pStage H s β c j 1 z)
  let G2 : ℂ → ℝ := fun z => rampG δ (pStage H s β c j 2 z)
  let rhsFn : ℂ → ℝ := fun z => L0 z + L1 z + L2 z + 2 * (G0 z + G1 z + G2 z) - 3
  have hpt : ∀ z : ℂ,
      rampG δ (pStage H s β c j col z) - rampE δ (pStage H s β c j col z) ≤ rhsFn z := by
    intro z
    have hsum := pStage_sum_eq_one (β := β) hH hs hc j z
    rw [Fin.sum_univ_three] at hsum
    dsimp only [rhsFn, L0, L1, L2, G0, G1, G2]
    fin_cases col
    · change rampG δ (pStage H s β c j 0 z) - rampE δ (pStage H s β c j 0 z) ≤ _
      have hg := (ramp_gap_le hδ0 hδ6 hsum).2
      have hs0 := ramp_slack_nonneg hδ0 hsum
      linarith
    · change rampG δ (pStage H s β c j 1 z) - rampE δ (pStage H s β c j 1 z) ≤ _
      have hsum' : pStage H s β c j 1 z + pStage H s β c j 0 z + pStage H s β c j 2 z = 1 := by
        linarith
      have hg := (ramp_gap_le hδ0 hδ6 hsum').2
      have hs1 := ramp_slack_nonneg hδ0 hsum'
      linarith
    · change rampG δ (pStage H s β c j 2 z) - rampE δ (pStage H s β c j 2 z) ≤ _
      have hsum' : pStage H s β c j 2 z + pStage H s β c j 0 z + pStage H s β c j 1 z = 1 := by
        linarith
      have hg := (ramp_gap_le hδ0 hδ6 hsum').2
      have hs2 := ramp_slack_nonneg hδ0 hsum'
      linarith
  have hD : 0 < stageRad H γ j := stageRad_pos hH j
  have hL0m : Measurable L0 := (measurable_rampL δ).comp (pStage_measurable hc j 0)
  have hL1m : Measurable L1 := (measurable_rampL δ).comp (pStage_measurable hc j 1)
  have hL2m : Measurable L2 := (measurable_rampL δ).comp (pStage_measurable hc j 2)
  have hG0m : Measurable G0 := (measurable_rampG δ).comp (pStage_measurable hc j 0)
  have hG1m : Measurable G1 := (measurable_rampG δ).comp (pStage_measurable hc j 1)
  have hG2m : Measurable G2 := (measurable_rampG δ).comp (pStage_measurable hc j 2)
  have hL0b : ∀ z, |L0 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)
  have hL1b : ∀ z, |L1 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)
  have hL2b : ∀ z, |L2 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)
  have hG0b : ∀ z, |G0 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _)
  have hG1b : ∀ z, |G1 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _)
  have hG2b : ∀ z, |G2 z| ≤ 1 := fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _)
  have hL_meas : Measurable (fun z => L0 z + L1 z + L2 z) := (hL0m.add hL1m).add hL2m
  have hG_meas : Measurable (fun z => G0 z + G1 z + G2 z) := (hG0m.add hG1m).add hG2m
  have hL_bd : ∀ z, |L0 z + L1 z + L2 z| ≤ 3 := fun z => by
    have h1 := abs_add_le (L0 z + L1 z) (L2 z)
    have h2 := abs_add_le (L0 z) (L1 z)
    linarith [hL0b z, hL1b z, hL2b z]
  have hG_bd : ∀ z, |G0 z + G1 z + G2 z| ≤ 3 := fun z => by
    have h1 := abs_add_le (G0 z + G1 z) (G2 z)
    have h2 := abs_add_le (G0 z) (G1 z)
    linarith [hG0b z, hG1b z, hG2b z]
  have h2G_bd : ∀ z, |2 * (G0 z + G1 z + G2 z)| ≤ 6 := fun z => by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hG_bd z]
  have hrhs_m : Measurable rhsFn := (hL_meas.add (measurable_const.mul hG_meas)).sub measurable_const
  have hrhs_bd : ∀ z, |rhsFn z| ≤ 12 := fun z => by
    dsimp only [rhsFn]
    have h1 := abs_sub (L0 z + L1 z + L2 z + 2 * (G0 z + G1 z + G2 z)) 3
    have h2 := abs_add_le (L0 z + L1 z + L2 z) (2 * (G0 z + G1 z + G2 z))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h1
    linarith [hL_bd z, h2G_bd z]
  have hlhs_m : Measurable (fun z => rampG δ (pStage H s β c j col z) - rampE δ (pStage H s β c j col z)) :=
    ((measurable_rampG δ).comp (pStage_measurable hc j col)).sub
      ((measurable_rampE δ).comp (pStage_measurable hc j col))
  have hlhs_bd : ∀ z, |rampG δ (pStage H s β c j col z) - rampE δ (pStage H s β c j col z)| ≤ 12 := fun z => by
    have h1 := abs_sub (rampG δ (pStage H s β c j col z)) (rampE δ (pStage H s β c j col z))
    linarith [abs_le_one_of_mem_Icc (rampG_mem_Icc δ (pStage H s β c j col z)),
      abs_le_one_of_mem_Icc (rampE_mem_Icc δ (pStage H s β c j col z))]
  have hmono := diskAvg_mono hD hlhs_m hrhs_m hlhs_bd hrhs_bd hpt x
  have hrhs_eq : diskAvg (stageRad H γ j) rhsFn x =
      qStage H s β γ δ c j 0 x + qStage H s β γ δ c j 1 x + qStage H s β γ δ c j 2 x +
      2 * (mStage H s β γ δ c j 0 x + mStage H s β γ δ c j 1 x + mStage H s β γ δ c j 2 x) - 3 := by
    have h2G_m : Measurable (fun z => 2 * (G0 z + G1 z + G2 z)) := measurable_const.mul hG_meas
    have hLG_m : Measurable (fun z => (L0 z + L1 z + L2 z) + 2 * (G0 z + G1 z + G2 z)) :=
      hL_meas.add h2G_m
    have hL01_m : Measurable (fun z => L0 z + L1 z) := hL0m.add hL1m
    have hG01_m : Measurable (fun z => G0 z + G1 z) := hG0m.add hG1m
    dsimp only [rhsFn]
    rw [diskAvg_sub (M := 9) (f := fun z => (L0 z + L1 z + L2 z) + 2 * (G0 z + G1 z + G2 z))
        (g := fun _ => (3 : ℝ)) hLG_m measurable_const
        (fun z => (abs_add_le _ _).trans (by linarith [hL_bd z, h2G_bd z])) (fun _ => by norm_num) x,
      diskAvg_const hD 3 x,
      diskAvg_add (M := 6) (f := fun z => L0 z + L1 z + L2 z) (g := fun z => 2 * (G0 z + G1 z + G2 z))
        hL_meas h2G_m (fun z => (hL_bd z).trans (by norm_num)) h2G_bd x,
      diskAvg_const_mul,
      diskAvg_add (M := 2) (f := fun z => L0 z + L1 z) (g := L2) hL01_m hL2m
        (fun z => (abs_add_le _ _).trans (by linarith [hL0b z, hL1b z]))
        (fun z => (hL2b z).trans (by norm_num)) x,
      diskAvg_add (M := 1) hL0m hL1m hL0b hL1b x,
      diskAvg_add (M := 2) (f := fun z => G0 z + G1 z) (g := G2) hG01_m hG2m
        (fun z => (abs_add_le _ _).trans (by linarith [hG0b z, hG1b z]))
        (fun z => (hG2b z).trans (by norm_num)) x,
      diskAvg_add (M := 1) hG0m hG1m hG0b hG1b x]
    rfl
  rwa [hrhs_eq] at hmono

/-! ### 2. Spindle geometry and rotational shift invariance -/

lemma spindleEdge_mem (e : Fin 11) : spindleEdge e ∈ Graham.Spindle.edges := by
  fin_cases e <;> simp [spindleEdge, Graham.Spindle.edges]

lemma spindleEdge_unit (e : Fin 11) :
    ‖Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1‖ = 1 := by
  rw [norm_sub_rev]
  exact Graham.Spindle.unit (spindleEdge e) (spindleEdge_mem e)

lemma spindle_vertex_zero : Graham.Spindle.vertices 0 = 0 := rfl

lemma spindle_vertex_norm_le_two (i : Fin 7) : ‖Graham.Spindle.vertices i‖ ≤ 2 := by
  let a : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
  let b : ℂ := ⟨Real.sqrt 3 / 2, -1 / 2⟩
  let u : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h11 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have na : ‖a‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [a]; nlinarith
  have nb : ‖b‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [b]; nlinarith
  have nu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [u]; nlinarith
  have nab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
  change ‖(![0, a, b, a + b, u * a, u * b, u * (a + b)] : Fin 7 → ℂ) i‖ ≤ 2
  fin_cases i
  · simp
  · simp [na]
  · simp [nb]
  · simpa using nab
  · simp [nu, na]
  · simp [nu, nb]
  · simpa [norm_mul, nu] using nab

/-- Step vector from stage `j` node + `y_j` to edge-`e` child, before rotating by `e^{i θ_j}`. -/
def stepVec (H : ℝ) (e : Fin 11) : ℂ :=
  Graham.Spindle.vertices (spindleEdge e).1 +
    Complex.I * (H : ℂ) *
      (Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1)

lemma stepVec_zero_norm {H : ℝ} (hH : 0 < H) : ‖stepVec H 0‖ = H := by
  have h0v : Graham.Spindle.vertices (spindleEdge 0).1 = 0 := rfl
  have hu := spindleEdge_unit 0
  unfold stepVec
  rw [h0v, zero_add, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, ← h0v, hu, mul_one]

lemma stepVec_norm_bounds {H : ℝ} (hH : 100 ≤ H) (e : Fin 11) :
    H / 2 ≤ ‖stepVec H e‖ ∧ ‖stepVec H e‖ ≤ 2 * H := by
  have hHpos : 0 < H := by linarith
  have h2 : ‖Complex.I * (H : ℂ) *
      (Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1)‖ = H := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hHpos, spindleEdge_unit e, mul_one]
  have hv : ‖Graham.Spindle.vertices (spindleEdge e).1‖ ≤ 2 :=
    spindle_vertex_norm_le_two (spindleEdge e).1
  unfold stepVec
  constructor
  · have hsub := norm_sub_le
      (Graham.Spindle.vertices (spindleEdge e).1 +
        Complex.I * (H : ℂ) *
          (Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1))
      (Graham.Spindle.vertices (spindleEdge e).1)
    simp only [add_sub_cancel_left] at hsub
    rw [h2] at hsub
    linarith
  · calc ‖Graham.Spindle.vertices (spindleEdge e).1 +
          Complex.I * (H : ℂ) *
            (Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1)‖
        ≤ ‖Graham.Spindle.vertices (spindleEdge e).1‖ +
          ‖Complex.I * (H : ℂ) *
            (Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1)‖ :=
          norm_add_le _ _
      _ ≤ 2 + H := by rw [h2]; linarith
      _ ≤ 2 * H := by linarith

lemma complex_eq_norm_mul_exp_I_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  apply Complex.ext
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_mul_cos_arg]
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_mul_sin_arg]

lemma exp_I_add_two_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

lemma setIntegral_Ioo_two_pi_add {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) (φ : ℝ) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f (θ + φ) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h2pi, ← intervalIntegral.integral_of_le h2pi]
  rw [intervalIntegral.integral_comp_add_right f φ]
  rw [zero_add, add_comm (2 * Real.pi) φ]
  have h := hper.intervalIntegral_add_eq (t := φ) (s := 0)
  rw [zero_add] at h
  exact h

lemma setIntegral_Ioo_two_pi_mul_unit (g : ℂ → ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g (u * Complex.exp (Complex.I * (θ : ℂ))) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g (Complex.exp (Complex.I * (θ : ℂ))) := by
  have hu_eq : u = Complex.exp (Complex.I * (Complex.arg u : ℂ)) := by
    have h := complex_eq_norm_mul_exp_I_arg u
    rwa [hu, Complex.ofReal_one, one_mul] at h
  let f : ℝ → ℝ := fun θ => g (Complex.exp (Complex.I * (θ : ℂ)))
  have hper : Function.Periodic f (2 * Real.pi) := fun θ => by
    dsimp only [f]; rw [exp_I_add_two_pi]
  have hrew : (fun θ : ℝ => g (u * Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ => f (θ + Complex.arg u) := by
    ext θ
    dsimp only [f]
    conv_lhs => rw [hu_eq]
    rw [← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew]
  exact setIntegral_Ioo_two_pi_add hper (Complex.arg u)

/-! ### 3. One-path three-stage probability space and integral lemmas -/

/-- Underlying sample space `(x, (y₀, θ₀), (y₁, θ₁), (y₂, θ₂))` for the three-stage experiment. -/
abbrev PathOmega : Type := ℂ × (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)

/-- Uniform probability measure on a measurable subset `A ⊆ ℂ` of positive finite volume. -/
def unifC (A : Set ℂ) : Measure ℂ :=
  (MeasureTheory.volume A)⁻¹ • MeasureTheory.volume.restrict A

/-- Uniform probability measure on `B(0, r) ⊆ ℂ`. -/
def unifBall (r : ℝ) : Measure ℂ :=
  unifC (Metric.ball (0 : ℂ) r)

/-- Uniform probability measure on `(0, 2π) ⊆ ℝ`. -/
def unifAngle : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • MeasureTheory.volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))

/-- One stage's independent randomness `(y_j, θ_j) ~ Unif(B(0, r)) × Unif(0, 2π)`. -/
def stepLaw (r : ℝ) : Measure (ℂ × ℝ) :=
  (unifBall r).prod unifAngle

/-- Product probability measure for the three-stage one-path experiment. -/
def pathMeasure (R_set : Set ℂ) (D₀ D₁ D₂ : ℝ) : Measure PathOmega :=
  (unifC R_set).prod ((stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂)))

lemma isProbabilityMeasure_unifC {A : Set ℂ} (h0 : MeasureTheory.volume A ≠ 0) (htop : MeasureTheory.volume A ≠ ∞) :
    IsProbabilityMeasure (unifC A) := by
  constructor
  simp [unifC, ENNReal.inv_mul_cancel h0 htop]

lemma isProbabilityMeasure_unifBall {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (unifBall r) := by
  apply isProbabilityMeasure_unifC
  · rw [volume_ball_complex_eq_ofReal 0 hr]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact measure_ball_lt_top.ne

instance : IsProbabilityMeasure unifAngle := by
  constructor
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [unifAngle, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_stepLaw {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (stepLaw r) := by
  have := isProbabilityMeasure_unifBall hr
  unfold stepLaw
  infer_instance

lemma isProbabilityMeasure_pathMeasure {R_set : Set ℂ} (h0 : MeasureTheory.volume R_set ≠ 0)
    (htop : MeasureTheory.volume R_set ≠ ∞) {D₀ D₁ D₂ : ℝ} (h0' : 0 < D₀) (h1' : 0 < D₁) (h2' : 0 < D₂) :
    IsProbabilityMeasure (pathMeasure R_set D₀ D₁ D₂) := by
  have := isProbabilityMeasure_unifC h0 htop
  have := isProbabilityMeasure_stepLaw h0'
  have := isProbabilityMeasure_stepLaw h1'
  have := isProbabilityMeasure_stepLaw h2'
  unfold pathMeasure
  infer_instance

lemma integral_unifC (A : Set ℂ) (f : ℂ → ℝ) :
    ∫ x, f x ∂(unifC A) = (MeasureTheory.volume.real A)⁻¹ * ∫ x in A, f x := by
  unfold unifC
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

lemma integral_unifBall {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ∫ y, f y ∂(unifBall r) = (Real.pi * r ^ 2)⁻¹ * ∫ y in Metric.ball (0 : ℂ) r, f y := by
  unfold unifBall
  rw [integral_unifC, Measure.real_def, volume_ball_complex_toReal 0 hr]

lemma integral_unifBall_add_eq_diskAvg {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) (x : ℂ) :
    ∫ y, f (x + y) ∂(unifBall r) = diskAvg r f x := by
  rw [integral_unifBall hr]
  rfl

lemma integral_unifAngle (f : ℝ → ℝ) :
    ∫ θ, f θ ∂unifAngle = (2 * Real.pi)⁻¹ * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), f θ := by
  unfold unifAngle
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma ae_mem_unifC {A : Set ℂ} (hAm : MeasurableSet A) :
    ∀ᵐ x ∂(unifC A), x ∈ A := by
  rw [ae_iff]
  simp only [unifC, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply' hAm]
  have hempty : {a : ℂ | ¬a ∈ A} ∩ A = ∅ := by ext x; simp
  rw [hempty, measure_empty, mul_zero]

lemma ae_mem_unifBall (r : ℝ) : ∀ᵐ y ∂(unifBall r), y ∈ Metric.ball (0 : ℂ) r :=
  ae_mem_unifC measurableSet_ball

lemma integrable_of_bounded_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)⟩

/-- Stage-`j` disk offset `y_j` in `PathOmega`. -/
def stepY (ω : PathOmega) : Fin 3 → ℂ
  | 0 => ω.2.1.1
  | 1 => ω.2.2.1.1
  | 2 => ω.2.2.2.1

/-- Stage-`j` rotation angle `θ_j` in `PathOmega`. -/
def stepθ (ω : PathOmega) : Fin 3 → ℝ
  | 0 => ω.2.1.2
  | 1 => ω.2.2.1.2
  | 2 => ω.2.2.2.2

/-- Node position `X_j` (`j : Fin 4`) along the distinguished edge `0 = (0, 1)`. -/
def nodePos (H : ℝ) (ω : PathOmega) : Fin 4 → ℂ
  | 0 => ω.1
  | 1 => ω.1 + ω.2.1.1 + Complex.exp (Complex.I * (ω.2.1.2 : ℂ)) * stepVec H 0
  | 2 => (ω.1 + ω.2.1.1 + Complex.exp (Complex.I * (ω.2.1.2 : ℂ)) * stepVec H 0) +
           ω.2.2.1.1 + Complex.exp (Complex.I * (ω.2.2.1.2 : ℂ)) * stepVec H 0
  | 3 => ((ω.1 + ω.2.1.1 + Complex.exp (Complex.I * (ω.2.1.2 : ℂ)) * stepVec H 0) +
           ω.2.2.1.1 + Complex.exp (Complex.I * (ω.2.2.1.2 : ℂ)) * stepVec H 0) +
           ω.2.2.2.1 + Complex.exp (Complex.I * (ω.2.2.2.2 : ℂ)) * stepVec H 0

/-- Spindle vertex `V_i(j) = X_j + y_j + e^{i θ_j} v_i`. -/
def vertexPos (H : ℝ) (ω : PathOmega) (j : Fin 3) (i : Fin 7) : ℂ :=
  nodePos H ω ⟨j.1, by omega⟩ + stepY ω j +
    Complex.exp (Complex.I * (stepθ ω j : ℂ)) * Graham.Spindle.vertices i

/-- Child node `X'_e(j) = X_j + y_j + e^{i θ_j} stepVec(H, e)` along edge `e`. -/
def childPos (H : ℝ) (ω : PathOmega) (j : Fin 3) (e : Fin 11) : ℂ :=
  nodePos H ω ⟨j.1, by omega⟩ + stepY ω j +
    Complex.exp (Complex.I * (stepθ ω j : ℂ)) * stepVec H e

lemma childPos_zero_eq_nodePos (H : ℝ) (ω : PathOmega) (j : Fin 3) :
    childPos H ω j 0 = nodePos H ω ⟨j.1 + 1, by omega⟩ := by
  fin_cases j <;> rfl

lemma measurable_stepY (j : Fin 3) : Measurable (fun ω : PathOmega => stepY ω j) := by
  fin_cases j <;> simp only [stepY] <;> fun_prop

lemma measurable_stepθ (j : Fin 3) : Measurable (fun ω : PathOmega => stepθ ω j) := by
  fin_cases j <;> simp only [stepθ] <;> fun_prop

lemma measurable_nodePos (H : ℝ) (j : Fin 4) : Measurable (fun ω : PathOmega => nodePos H ω j) := by
  fin_cases j <;> simp only [nodePos] <;> fun_prop

lemma measurable_vertexPos (H : ℝ) (j : Fin 3) (i : Fin 7) :
    Measurable (fun ω : PathOmega => vertexPos H ω j i) := by
  unfold vertexPos
  have h1 := measurable_nodePos H ⟨j.1, by omega⟩
  have h2 := measurable_stepY j
  have h3 := measurable_stepθ j
  fun_prop

lemma measurable_childPos (H : ℝ) (j : Fin 3) (e : Fin 11) :
    Measurable (fun ω : PathOmega => childPos H ω j e) := by
  unfold childPos
  have h1 := measurable_nodePos H ⟨j.1, by omega⟩
  have h2 := measurable_stepY j
  have h3 := measurable_stepθ j
  fun_prop

/-- Observable map `PathOmega → PathSpace` recording `hWeight`, `nWeight`, `mWeight`, `qStage`. -/
def obsMap (H s β γ δ : ℝ) (hH : 0 < H) (c : ℂ → Fin 3) (hc : Measurable c) :
    PathOmega → PathSpace := fun ω j col =>
  (fun i => ⟨hWeight H s β γ δ c j.1 col (vertexPos H ω j i),
      hWeight_mem_Icc hH hc j.1 col _⟩,
   ⟨nWeight H s β γ δ c j.1 col (vertexPos H ω j 0),
      nWeight_mem_Icc hH hc j.1 col _⟩,
   ⟨mWeight H s β γ δ c j.1 col (vertexPos H ω j 1),
      mWeight_mem_Icc hH hc j.1 col _⟩,
   fun e => ⟨qStage H s β γ δ c (j.1 + 1) col (childPos H ω j e),
      qStage_mem_Icc hH hc (j.1 + 1) col _⟩)

lemma measurable_obsMap (H s β γ δ : ℝ) (hH : 0 < H) (c : ℂ → Fin 3) (hc : Measurable c) :
    Measurable (obsMap H s β γ δ hH c hc) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun col => ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · refine Measurable.of_eval fun i => Measurable.subtype_mk
      ((hWeight_measurable hc j.1 col).comp (measurable_vertexPos H j i))
  · exact Measurable.subtype_mk ((nWeight_measurable hc j.1 col).comp (measurable_vertexPos H j 0))
  · exact Measurable.subtype_mk ((mWeight_measurable hc j.1 col).comp (measurable_vertexPos H j 1))
  · refine Measurable.of_eval fun e => Measurable.subtype_mk
      ((qStage_measurable hc (j.1 + 1) col).comp (measurable_childPos H j e))

/-! #### Core integration lemmas on `pathMeasure` -/

/-- Integrating a function of `ω.1` alone under `pathMeasure`. -/
lemma integral_pathMeasure_root {R_set : Set ℂ} (h0 : MeasureTheory.volume R_set ≠ 0) (htop : MeasureTheory.volume R_set ≠ ∞)
    {D₀ D₁ D₂ : ℝ} (h0' : 0 < D₀) (h1' : 0 < D₁) (h2' : 0 < D₂)
    {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    ∫ ω, f ω.1 ∂(pathMeasure R_set D₀ D₁ D₂) = ∫ x, f x ∂(unifC R_set) := by
  have := isProbabilityMeasure_unifC h0 htop
  have := isProbabilityMeasure_stepLaw h0'
  have := isProbabilityMeasure_stepLaw h1'
  have := isProbabilityMeasure_stepLaw h2'
  have := isProbabilityMeasure_pathMeasure h0 htop h0' h1' h2'
  have hint : Integrable (fun ω : PathOmega => f ω.1) (pathMeasure R_set D₀ D₁ D₂) :=
    integrable_of_bounded_prob _ (hf.comp measurable_fst) (fun ω => hb ω.1)
  unfold pathMeasure at hint ⊢
  rw [MeasureTheory.integral_prod _ hint]
  simp

/-- Bounded-density edge `Φ` bound (Bounds 2 & 3): controls `∫ Phi(f₁(V_u), f₂(V_v), f₃(X'_e))`
by `(300 / η)` times the planar `B(0, 10 H) × (0, 2π)` average. -/
lemma integral_pathMeasure_edge_Phi_le
    {H η D₀ D₁ D₂ : ℝ} (hH : 100 ≤ H) (hη : 0 < η)
    (hD₀_pos : 0 < D₀) (hD₁_pos : 0 < D₁) (hD₂_pos : 0 < D₂)
    (hD₀_le : D₀ ≤ H) (hD₁_le : D₁ ≤ H) (hD₂_le : D₂ ≤ H)
    {R_set : Set ℂ} (hRm : MeasurableSet R_set) (hRsub : R_set ⊆ Metric.ball (0 : ℂ) H)
    (hRvol : MeasureTheory.volume.real R_set = (η / 3) * (Real.pi * H ^ 2))
    {f₁ f₂ f₃ : ℂ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hm₁ : ∀ z, f₁ z ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ z, f₂ z ∈ Icc (0 : ℝ) 1)
    (hm₃ : ∀ z, f₃ z ∈ Icc (0 : ℝ) 1)
    (j : Fin 3) (e : Fin 11) :
    ∫ ω, Phi (f₁ (vertexPos H ω j (spindleEdge e).1))
             (f₂ (vertexPos H ω j (spindleEdge e).2))
             (f₃ (childPos H ω j e)) ∂(pathMeasure R_set D₀ D₁ D₂) ≤
      (300 / η) * ((1 / (Real.pi * (10 * H) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (10 * H),
            Phi (f₁ z)
                (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hHpos : 0 < H := by linarith
  have hRtop : MeasureTheory.volume R_set ≠ ∞ := ((measure_mono hRsub).trans_lt measure_ball_lt_top).ne
  have hR0 : MeasureTheory.volume R_set ≠ 0 := by
    intro h
    have h1 : MeasureTheory.volume.real R_set = 0 := by simp [Measure.real_def, h]
    rw [hRvol] at h1
    have hpos : 0 < (η / 3) * (Real.pi * H ^ 2) := by positivity
    linarith
  have := isProbabilityMeasure_unifC hR0 hRtop
  have := isProbabilityMeasure_unifBall hD₀_pos
  have := isProbabilityMeasure_unifBall hD₁_pos
  have := isProbabilityMeasure_unifBall hD₂_pos
  have := isProbabilityMeasure_stepLaw hD₀_pos
  have := isProbabilityMeasure_stepLaw hD₁_pos
  have := isProbabilityMeasure_stepLaw hD₂_pos
  have := isProbabilityMeasure_pathMeasure hR0 hRtop hD₀_pos hD₁_pos hD₂_pos
  let F : PathOmega → ℝ := fun ω =>
    Phi (f₁ (vertexPos H ω j (spindleEdge e).1))
        (f₂ (vertexPos H ω j (spindleEdge e).2))
        (f₃ (childPos H ω j e))
  have hF_meas : Measurable F :=
    measurable_Phi
      (hf₁.comp (measurable_vertexPos H j (spindleEdge e).1))
      (hf₂.comp (measurable_vertexPos H j (spindleEdge e).2))
      (hf₃.comp (measurable_childPos H j e))
  have hF_bd : ∀ ω, |F ω| ≤ 2 := fun ω => by
    rw [abs_of_nonneg (Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
    exact Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)
  have hF_int : Integrable F (pathMeasure R_set D₀ D₁ D₂) :=
    integrable_of_bounded_prob _ hF_meas hF_bd
  let μTail : Measure ((ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)) :=
    (stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂))
  have : IsProbabilityMeasure μTail := by dsimp only [μTail]; infer_instance
  -- Swap `x = ω.1` inside `μTail`.
  change ∫ ω, F ω ∂((unifC R_set).prod μTail) ≤ _
  rw [MeasureTheory.integral_prod_symm F hF_int]
  set w_e : ℂ := Graham.Spindle.vertices (spindleEdge e).2 - Graham.Spindle.vertices (spindleEdge e).1
  have hw_e : ‖w_e‖ = 1 := spindleEdge_unit e
  let g : ℝ → ℝ := fun θ =>
    ∫ z in Metric.ball (0 : ℂ) (10 * H),
      Phi (f₁ z)
          (f₂ (z + w_e * Complex.exp (Complex.I * (θ : ℂ))))
          (f₃ (z + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (θ : ℂ)))))
  have hg_meas : Measurable g := by
    have hexp : Measurable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    have hprod : Measurable (fun p : ℝ × ℂ =>
        Phi (f₁ p.2)
            (f₂ (p.2 + w_e * Complex.exp (Complex.I * (p.1 : ℂ))))
            (f₃ (p.2 + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (p.1 : ℂ)))))) :=
      measurable_Phi
        (hf₁.comp measurable_snd)
        (hf₂.comp (measurable_snd.add (measurable_const.mul (hexp.comp measurable_fst))))
        (hf₃.comp (measurable_snd.add
          (measurable_const.mul (measurable_const.mul (hexp.comp measurable_fst)))))
    exact (StronglyMeasurable.integral_prod_right' hprod.stronglyMeasurable).measurable
  have hg_bd : ∀ θ, |g θ| ≤ 2 * (Real.pi * (10 * H) ^ 2) := fun θ => by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun z _ =>
      Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
    calc ∫ z in Metric.ball (0 : ℂ) (10 * H),
          Phi (f₁ z)
              (f₂ (z + w_e * Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (θ : ℂ)))))
        ≤ ∫ _ in Metric.ball (0 : ℂ) (10 * H), (2 : ℝ) := by
          refine setIntegral_mono ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
            fun z => Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)
          exact integrableOn_ball_of_bounded (M := 2)
            (f := fun z => Phi (f₁ z)
              (f₂ (z + w_e * Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (θ : ℂ))))))
            (measurable_Phi hf₁
              (hf₂.comp (measurable_id.add measurable_const))
              (hf₃.comp (measurable_id.add measurable_const)))
            (fun z => by
              rw [abs_of_nonneg (Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
              exact Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)) 0 (10 * H)
      _ = 2 * (Real.pi * (10 * H) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            volume_ball_complex_toReal 0 (by positivity)]
  -- Good event in `μTail`: all three disk offsets lie in their respective balls.
  have hae_y : ∀ᵐ s ∂μTail,
      s.1.1 ∈ Metric.ball (0 : ℂ) D₀ ∧ s.2.1.1 ∈ Metric.ball (0 : ℂ) D₁ ∧
        s.2.2.1 ∈ Metric.ball (0 : ℂ) D₂ := by
    have h0 : ∀ᵐ s ∂μTail, s.1.1 ∈ Metric.ball (0 : ℂ) D₀ := by
      have h1 : ∀ᵐ p ∂(stepLaw D₀), p.1 ∈ Metric.ball (0 : ℂ) D₀ :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₀)
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    have h1 : ∀ᵐ s ∂μTail, s.2.1.1 ∈ Metric.ball (0 : ℂ) D₁ := by
      have ha : ∀ᵐ p ∂(stepLaw D₁), p.1 ∈ Metric.ball (0 : ℂ) D₁ :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₁)
      have hb : ∀ᵐ q ∂((stepLaw D₁).prod (stepLaw D₂)), q.1.1 ∈ Metric.ball (0 : ℂ) D₁ :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ha
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hb
    have h2 : ∀ᵐ s ∂μTail, s.2.2.1 ∈ Metric.ball (0 : ℂ) D₂ := by
      have ha : ∀ᵐ p ∂(stepLaw D₂), p.1 ∈ Metric.ball (0 : ℂ) D₂ :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₂)
      have hb : ∀ᵐ q ∂((stepLaw D₁).prod (stepLaw D₂)), q.2.1 ∈ Metric.ball (0 : ℂ) D₂ :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ha
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hb
    filter_upwards [h0, h1, h2] with s hs0 hs1 hs2 using ⟨hs0, hs1, hs2⟩
  -- Pointwise bound on the inner `x`-integral for every good `s`.
  have hinner_le : ∀ᵐ s ∂μTail,
      ∫ x, F (x, s) ∂(unifC R_set) ≤ (MeasureTheory.volume.real R_set)⁻¹ * g (stepθ (0, s) j) := by
    filter_upwards [hae_y] with s ⟨hy0, hy1, hy2⟩
    rw [integral_unifC]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set v₀ : ℂ := vertexPos H (0, s) j (spindleEdge e).1
    set θ : ℝ := stepθ (0, s) j
    have hv₀_norm : ‖v₀‖ < 8 * H := by
      have h0n : ‖s.1.1‖ < H := by
        have : ‖s.1.1‖ < D₀ := by simpa [mem_ball, dist_zero_right] using hy0
        linarith
      have h1n : ‖s.2.1.1‖ < H := by
        have : ‖s.2.1.1‖ < D₁ := by simpa [mem_ball, dist_zero_right] using hy1
        linarith
      have h2n : ‖s.2.2.1‖ < H := by
        have : ‖s.2.2.1‖ < D₂ := by simpa [mem_ball, dist_zero_right] using hy2
        linarith
      have hsv : ‖stepVec H 0‖ = H := stepVec_zero_norm hHpos
      have hv_le : ‖Graham.Spindle.vertices (spindleEdge e).1‖ ≤ 2 :=
        spindle_vertex_norm_le_two _
      have hexp1 : ∀ α : ℝ, ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := fun α => by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      dsimp only [v₀, vertexPos]
      fin_cases j
      · simp only [nodePos, stepY, stepθ, zero_add]
        calc ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖
            ≤ ‖s.1.1‖ + ‖Complex.exp (Complex.I * (s.1.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖ :=
              norm_add_le _ _
          _ = ‖s.1.1‖ + ‖Graham.Spindle.vertices (spindleEdge e).1‖ := by
              rw [norm_mul, hexp1, one_mul]
          _ < 8 * H := by linarith
      · simp only [nodePos, stepY, stepθ, zero_add]
        calc ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
              Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖
            ≤ ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1‖ +
              ‖Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖ :=
              norm_add_le _ _
          _ ≤ (‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖ + ‖s.2.1.1‖) +
              ‖Graham.Spindle.vertices (spindleEdge e).1‖ := by
              rw [norm_mul, hexp1, one_mul]; gcongr; exact norm_add_le _ _
          _ ≤ ((‖s.1.1‖ + ‖Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖) + ‖s.2.1.1‖) +
              ‖Graham.Spindle.vertices (spindleEdge e).1‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖s.1.1‖ + H + ‖s.2.1.1‖ + ‖Graham.Spindle.vertices (spindleEdge e).1‖ := by
              rw [norm_mul, hexp1, one_mul, hsv]
          _ < 8 * H := by linarith
      · simp only [nodePos, stepY, stepθ, zero_add]
        have hstep1 : ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖ < 2 * H := by
          calc ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖
              ≤ ‖s.1.1‖ + ‖Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖ := norm_add_le _ _
            _ = ‖s.1.1‖ + H := by rw [norm_mul, hexp1, one_mul, hsv]
            _ < 2 * H := by linarith
        have hstep2 : ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
            Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0‖ < 4 * H := by
          calc ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
                Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0‖
              ≤ ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1‖ +
                ‖Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0‖ := norm_add_le _ _
            _ ≤ (‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0‖ + ‖s.2.1.1‖) + H := by
                rw [norm_mul, hexp1, one_mul, hsv]; gcongr; exact norm_add_le _ _
            _ < 4 * H := by linarith
        calc ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
              Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0 + s.2.2.1 +
              Complex.exp (Complex.I * (s.2.2.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖
            ≤ ‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
                Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0 + s.2.2.1‖ +
              ‖Complex.exp (Complex.I * (s.2.2.2 : ℂ)) * Graham.Spindle.vertices (spindleEdge e).1‖ :=
              norm_add_le _ _
          _ ≤ (‖s.1.1 + Complex.exp (Complex.I * (s.1.2 : ℂ)) * stepVec H 0 + s.2.1.1 +
                Complex.exp (Complex.I * (s.2.1.2 : ℂ)) * stepVec H 0‖ + ‖s.2.2.1‖) +
              ‖Graham.Spindle.vertices (spindleEdge e).1‖ := by
              rw [norm_mul, hexp1, one_mul]; gcongr; exact norm_add_le _ _
          _ < 8 * H := by linarith
    -- Express `F (x, s)` as a translate of `Φ` by `v₀`.
    let hΦ : ℂ → ℝ := fun z =>
      Phi (f₁ z)
          (f₂ (z + w_e * Complex.exp (Complex.I * (θ : ℂ))))
          (f₃ (z + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (θ : ℂ)))))
    have hF_eq : ∀ x : ℂ, F (x, s) = hΦ (x + v₀) := fun x => by
      have hvp1 : vertexPos H (x, s) j (spindleEdge e).1 = x + v₀ := by
        dsimp only [v₀, vertexPos]
        fin_cases j <;> simp [nodePos, stepY, stepθ] <;> ring
      have hvp2 : vertexPos H (x, s) j (spindleEdge e).2 =
          (x + v₀) + w_e * Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [v₀, θ, w_e, vertexPos]
        fin_cases j <;> simp [nodePos, stepY, stepθ] <;> ring
      have hcp : childPos H (x, s) j e =
          (x + v₀) + Complex.I * (H : ℂ) * (w_e * Complex.exp (Complex.I * (θ : ℂ))) := by
        dsimp only [v₀, θ, w_e, childPos, vertexPos, stepVec]
        fin_cases j <;> simp [nodePos, stepY, stepθ] <;> ring
      dsimp only [F, hΦ]
      rw [hvp1, hvp2, hcp]
    simp_rw [hF_eq]
    -- Change of variables `z = x + v₀` and monotonicity `R_set + v₀ ⊆ B(0, 10 H)`.
    have hsub : (fun x : ℂ => x + v₀) '' R_set ⊆ Metric.ball (0 : ℂ) (10 * H) := by
      rintro z ⟨x, hx, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hxH : ‖x‖ < H := by simpa [Metric.mem_ball, dist_zero_right] using hRsub hx
      calc ‖x + v₀‖ ≤ ‖x‖ + ‖v₀‖ := norm_add_le _ _
        _ < 10 * H := by linarith
    have hshift_eq : ∫ x in R_set, hΦ (x + v₀) =
        ∫ z in (fun x : ℂ => x + v₀) '' R_set, hΦ z := by
      have hpre : (fun x : ℂ => x + v₀) ⁻¹' ((fun x : ℂ => x + v₀) '' R_set) = R_set := by
        ext x
        simp only [mem_preimage, mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [add_right_cancel hyx] at hy, fun hx => ⟨x, hx, rfl⟩⟩
      have him_m : MeasurableSet ((fun x : ℂ => x + v₀) '' R_set) :=
        (measurableEmbedding_addRight v₀).measurableSet_image.mpr hRm
      rw [← integral_indicator hRm, ← integral_indicator him_m]
      have hind : (fun x : ℂ => R_set.indicator (fun x => hΦ (x + v₀)) x) =
          fun x => ((fun x : ℂ => x + v₀) '' R_set).indicator hΦ (x + v₀) := by
        ext x
        by_cases hx : x ∈ R_set
        · simp [hx]
        · have hx' : x + v₀ ∉ (fun x : ℂ => x + v₀) '' R_set := by
            rw [← hpre] at hx; exact hx
          simp [hx]
      rw [hind]
      exact MeasureTheory.integral_add_right_eq_self _ v₀
    rw [hshift_eq]
    have hhΦ_int : IntegrableOn hΦ (Metric.ball (0 : ℂ) (10 * H)) MeasureTheory.volume :=
      integrableOn_ball_of_bounded (M := 2) (f := hΦ)
        (measurable_Phi hf₁
          (hf₂.comp (measurable_id.add measurable_const))
          (hf₃.comp (measurable_id.add measurable_const)))
        (fun z => by
          dsimp only [hΦ]
          rw [abs_of_nonneg (Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)]
          exact Phi_le_two (hm₁ _) (hm₂ _) (hm₃ _)) 0 (10 * H)
    exact setIntegral_mono_set hhΦ_int
      (Eventually.of_forall fun z => Phi_nonneg (hm₁ _).1 (hm₂ _).1 (hm₃ _).1)
      (Eventually.of_forall hsub)
  -- Integrate `hinner_le` over `μTail` and collapse the unused factors.
  have hRHS_int : Integrable (fun s => (MeasureTheory.volume.real R_set)⁻¹ * g (stepθ (0, s) j)) μTail := by
    have hmθ : Measurable (fun s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ) => stepθ (0, s) j) :=
      (measurable_stepθ j).comp (measurable_const.prodMk measurable_id)
    exact integrable_of_bounded_prob _ (measurable_const.mul (hg_meas.comp hmθ))
      (fun s => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hg_bd _) (by positivity))
  have hstep1 : ∫ s, (∫ x, F (x, s) ∂(unifC R_set)) ∂μTail ≤
      ∫ s, ((MeasureTheory.volume.real R_set)⁻¹ * g (stepθ (0, s) j)) ∂μTail :=
    integral_mono_ae hF_int.integral_prod_right hRHS_int hinner_le
  have hcollapse : ∫ s, g (stepθ (0, s) j) ∂μTail = ∫ θ, g θ ∂unifAngle := by
    fin_cases j
    · change ∫ s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ), g s.1.2 ∂μTail = ∫ θ, g θ ∂unifAngle
      dsimp only [μTail]
      rw [MeasureTheory.integral_prod (fun s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ) => g s.1.2)
        (integrable_of_bounded_prob _ (hg_meas.comp (measurable_snd.comp measurable_fst))
          (fun s => hg_bd _))]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [stepLaw]
      rw [MeasureTheory.integral_prod (fun p : ℂ × ℝ => g p.2)
        (integrable_of_bounded_prob _ (hg_meas.comp measurable_snd) (fun p => hg_bd _))]
      simp
    · change ∫ s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ), g s.2.1.2 ∂μTail = ∫ θ, g θ ∂unifAngle
      dsimp only [μTail]
      rw [MeasureTheory.integral_prod (fun s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ) => g s.2.1.2)
        (integrable_of_bounded_prob _
          (hg_meas.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
          (fun s => hg_bd _))]
      simp only [integral_const, probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod (fun q : (ℂ × ℝ) × (ℂ × ℝ) => g q.1.2)
        (integrable_of_bounded_prob _ (hg_meas.comp (measurable_snd.comp measurable_fst))
          (fun q => hg_bd _))]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [stepLaw]
      rw [MeasureTheory.integral_prod (fun p : ℂ × ℝ => g p.2)
        (integrable_of_bounded_prob _ (hg_meas.comp measurable_snd) (fun p => hg_bd _))]
      simp
    · change ∫ s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ), g s.2.2.2 ∂μTail = ∫ θ, g θ ∂unifAngle
      dsimp only [μTail]
      rw [MeasureTheory.integral_prod (fun s : (ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ) => g s.2.2.2)
        (integrable_of_bounded_prob _
          (hg_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          (fun s => hg_bd _))]
      simp only [integral_const, probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod (fun q : (ℂ × ℝ) × (ℂ × ℝ) => g q.2.2)
        (integrable_of_bounded_prob _ (hg_meas.comp (measurable_snd.comp measurable_snd))
          (fun q => hg_bd _))]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [stepLaw]
      rw [MeasureTheory.integral_prod (fun p : ℂ × ℝ => g p.2)
        (integrable_of_bounded_prob _ (hg_meas.comp measurable_snd) (fun p => hg_bd _))]
      simp
  rw [integral_const_mul, hcollapse, integral_unifAngle] at hstep1
  -- Remove `w_e` by rotational shift on `Ioo 0 (2π)`.
  have hrot : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ∫ z in Metric.ball (0 : ℂ) (10 * H),
          Phi (f₁ z)
              (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
              (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    exact setIntegral_Ioo_two_pi_mul_unit
      (fun u => ∫ z in Metric.ball (0 : ℂ) (10 * H),
        Phi (f₁ z) (f₂ (z + u)) (f₃ (z + Complex.I * (H : ℂ) * u))) hw_e
  rw [hrot] at hstep1
  have hcoeff : (MeasureTheory.volume.real R_set)⁻¹ * (2 * Real.pi)⁻¹ =
      (300 / η) * ((1 / (Real.pi * (10 * H) ^ 2)) * (1 / (2 * Real.pi))) := by
    rw [hRvol]
    field_simp [hη.ne', Real.pi_ne_zero, hHpos.ne']
    ring
  calc ∫ s, (∫ x, F (x, s) ∂(unifC R_set)) ∂μTail
      ≤ (MeasureTheory.volume.real R_set)⁻¹ * ((2 * Real.pi)⁻¹ *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (10 * H),
              Phi (f₁ z)
                  (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := hstep1
    _ = ((MeasureTheory.volume.real R_set)⁻¹ * (2 * Real.pi)⁻¹) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (10 * H),
              Phi (f₁ z)
                  (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by ring
    _ = (300 / η) * ((1 / (Real.pi * (10 * H) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            ∫ z in Metric.ball (0 : ℂ) (10 * H),
              Phi (f₁ z)
                  (f₂ (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (f₃ (z + Complex.I * (H : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
        rw [hcoeff]; ring

/-- Mean comparison (Bounds 6a, 6b, and the smoothing part of Bound 9):
`|E[P_a f(V_i(j))] - E[P_{D_j} f(X_j)]| ≤ 4 * M * (a + 2) / D_j`. -/
lemma integral_pathMeasure_vertex_sub_node_le
    {H a D₀ D₁ D₂ M : ℝ} (ha : 0 < a) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {R_set : Set ℂ} (hR0 : MeasureTheory.volume R_set ≠ 0) (hRtop : MeasureTheory.volume R_set ≠ ∞)
    {f : ℂ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (j : Fin 3) (i : Fin 7) :
    let Dj : ℝ := match j with | 0 => D₀ | 1 => D₁ | 2 => D₂
    |(∫ ω, diskAvg a f (vertexPos H ω j i) ∂(pathMeasure R_set D₀ D₁ D₂)) -
     (∫ ω, diskAvg Dj f (nodePos H ω ⟨j.1, by omega⟩) ∂(pathMeasure R_set D₀ D₁ D₂))| ≤
      4 * M * (a + 2) / Dj := by
  intro Dj
  have hDj : 0 < Dj := by fin_cases j <;> assumption
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hb 0)
  have := isProbabilityMeasure_unifC hR0 hRtop
  have := isProbabilityMeasure_unifBall hD₀
  have := isProbabilityMeasure_unifBall hD₁
  have := isProbabilityMeasure_unifBall hD₂
  have := isProbabilityMeasure_unifBall hDj
  have := isProbabilityMeasure_stepLaw hD₀
  have := isProbabilityMeasure_stepLaw hD₁
  have := isProbabilityMeasure_stepLaw hD₂
  have := isProbabilityMeasure_stepLaw hDj
  have := isProbabilityMeasure_pathMeasure hR0 hRtop hD₀ hD₁ hD₂
  -- Core pointwise estimate for fixed `(X, θ)` after integrating over `y ~ unifBall Dj`:
  have hcore : ∀ (X : ℂ) (θ : ℝ),
      |(∫ y, diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices i)
          ∂(unifBall Dj)) - diskAvg Dj f X| ≤ 4 * M * (a + 2) / Dj := by
    intro X θ
    set v : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices i
    have hv : ‖v‖ ≤ 2 := by
      dsimp only [v]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact spindle_vertex_norm_le_two i
    have heq : (fun y : ℂ => diskAvg a f (X + y + v)) = fun y => diskAvg a f ((X + v) + y) := by
      ext y; congr 1; ring
    rw [heq, integral_unifBall_add_eq_diskAvg hDj]
    have h1 := diskAvg_comp_sub_le ha hDj hf hb (X + v)
    have h2 := diskAvg_translate_sub_le hDj hf hb X v
    have h2' : |diskAvg Dj f (X + v) - diskAvg Dj f X| ≤ 4 * M * (2 / Dj) := by
      calc |diskAvg Dj f (X + v) - diskAvg Dj f X|
          ≤ 4 * M * (‖v‖ / Dj) := h2
        _ ≤ 4 * M * (2 / Dj) := by gcongr
    have htri := abs_sub_le (diskAvg Dj (diskAvg a f) (X + v)) (diskAvg Dj f (X + v)) (diskAvg Dj f X)
    calc |diskAvg Dj (diskAvg a f) (X + v) - diskAvg Dj f X|
        ≤ 4 * M * (a / Dj) + 4 * M * (2 / Dj) := by linarith
      _ = 4 * M * (a + 2) / Dj := by ring
  -- Rewrite the difference of expectations as an expectation of the pointwise difference.
  let dFun : PathOmega → ℝ := fun ω =>
    diskAvg a f (vertexPos H ω j i) - diskAvg Dj f (nodePos H ω ⟨j.1, by omega⟩)
  have h1_int : Integrable (fun ω => diskAvg a f (vertexPos H ω j i)) (pathMeasure R_set D₀ D₁ D₂) :=
    integrable_of_bounded_prob _ ((diskAvg_measurable hf).comp (measurable_vertexPos H j i))
      (fun ω => abs_diskAvg_le ha hf hb _)
  have h2_int : Integrable (fun ω => diskAvg Dj f (nodePos H ω ⟨j.1, by omega⟩))
      (pathMeasure R_set D₀ D₁ D₂) :=
    integrable_of_bounded_prob _ ((diskAvg_measurable hf).comp (measurable_nodePos H ⟨j.1, by omega⟩))
      (fun ω => abs_diskAvg_le hDj hf hb _)
  rw [← integral_sub h1_int h2_int]
  -- Helper: integrating over `(unifBall Dj).prod unifAngle` bounds the `y`-averaged difference.
  have hstep_bound : ∀ X : ℂ,
      |∫ p : ℂ × ℝ,
          (diskAvg a f (X + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) * Graham.Spindle.vertices i) -
           diskAvg Dj f X) ∂(stepLaw Dj)| ≤ 4 * M * (a + 2) / Dj := by
    intro X
    have hpi : Integrable (fun p : ℂ × ℝ =>
        diskAvg a f (X + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) * Graham.Spindle.vertices i) -
        diskAvg Dj f X) ((unifBall Dj).prod unifAngle) := by
      have hm : Measurable (fun p : ℂ × ℝ =>
          X + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) * Graham.Spindle.vertices i) := by fun_prop
      exact integrable_of_bounded_prob _ (C := 2 * M)
        (((diskAvg_measurable hf).comp hm).sub measurable_const)
        (fun p => (abs_sub _ _).trans (by
          linarith [abs_diskAvg_le ha hf hb (X + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
            Graham.Spindle.vertices i), abs_diskAvg_le hDj hf hb X]))
    unfold stepLaw
    rw [MeasureTheory.integral_prod_symm _ hpi]
    calc |∫ θ, (∫ y, (diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg Dj f X) ∂(unifBall Dj)) ∂unifAngle|
        = ‖∫ θ, (∫ y, (diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg Dj f X) ∂(unifBall Dj)) ∂unifAngle‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ, ‖∫ y, (diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg Dj f X) ∂(unifBall Dj)‖ ∂unifAngle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (4 * M * (a + 2) / Dj) ∂unifAngle := by
          refine integral_mono hpi.integral_prod_right.norm (integrable_const _) fun θ => ?_
          rw [Real.norm_eq_abs]
          have hsub_y : ∫ y, (diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
                Graham.Spindle.vertices i) - diskAvg Dj f X) ∂(unifBall Dj) =
              (∫ y, diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
                Graham.Spindle.vertices i) ∂(unifBall Dj)) - diskAvg Dj f X := by
            have hyi : Integrable (fun y => diskAvg a f (X + y + Complex.exp (Complex.I * (θ : ℂ)) *
                Graham.Spindle.vertices i)) (unifBall Dj) := by
              have hm : Measurable (fun y : ℂ => X + y + Complex.exp (Complex.I * (θ : ℂ)) *
                  Graham.Spindle.vertices i) := by fun_prop
              exact integrable_of_bounded_prob _ ((diskAvg_measurable hf).comp hm)
                (fun y => abs_diskAvg_le ha hf hb _)
            rw [integral_sub hyi (integrable_const _)]
            simp
          rw [hsub_y]
          exact hcore X θ
      _ = 4 * M * (a + 2) / Dj := by simp
  -- Collapse `pathMeasure` down to `stepLaw Dj` for each `j ∈ {0, 1, 2}`.
  have hdiff_int : Integrable dFun (pathMeasure R_set D₀ D₁ D₂) := h1_int.sub h2_int
  fin_cases j
  · -- j = 0: depends only on `(x, s₀)`.
    dsimp only [Dj] at *
    have hrew : ∫ ω, dFun ω ∂(pathMeasure R_set D₀ D₁ D₂) =
        ∫ x, (∫ p : ℂ × ℝ,
          (diskAvg a f (x + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) * Graham.Spindle.vertices i) -
           diskAvg D₀ f x) ∂(stepLaw D₀)) ∂(unifC R_set) := by
      unfold pathMeasure at hdiff_int ⊢
      rw [MeasureTheory.integral_prod _ hdiff_int]
      congr 1; ext x
      have hx_int : Integrable (fun s => dFun (x, s)) ((stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂))) :=
        integrable_of_bounded_prob _ (C := 2 * M)
          (((diskAvg_measurable hf).comp ((measurable_vertexPos H 0 i).comp
            (measurable_const.prodMk measurable_id))).sub
           ((diskAvg_measurable hf).comp ((measurable_nodePos H 0).comp
            (measurable_const.prodMk measurable_id))))
          (fun s => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₀ hf hb _)).trans (by linarith)))
      rw [MeasureTheory.integral_prod _ hx_int]
      congr 1; ext p
      simp [dFun, Dj, vertexPos, nodePos, stepY, stepθ]
    rw [hrew]
    calc |∫ x, (∫ p, (diskAvg a f (x + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₀ f x) ∂(stepLaw D₀)) ∂(unifC R_set)|
        = ‖∫ x, (∫ p, (diskAvg a f (x + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₀ f x) ∂(stepLaw D₀)) ∂(unifC R_set)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖∫ p, (diskAvg a f (x + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₀ f x) ∂(stepLaw D₀)‖ ∂(unifC R_set) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℂ, (4 * M * (a + 2) / D₀) ∂(unifC R_set) := by
          refine integral_mono ?_ (integrable_const _) (fun x => by
            rw [Real.norm_eq_abs]; exact hstep_bound x)
          have hm : Measurable (fun q : ℂ × (ℂ × ℝ) =>
              diskAvg a f (q.1 + q.2.1 + Complex.exp (Complex.I * (q.2.2 : ℂ)) *
                Graham.Spindle.vertices i) - diskAvg D₀ f q.1) := by
            have harg : Measurable (fun q : ℂ × (ℂ × ℝ) =>
                q.1 + q.2.1 + Complex.exp (Complex.I * (q.2.2 : ℂ)) *
                  Graham.Spindle.vertices i) := by fun_prop
            exact ((diskAvg_measurable hf).comp harg).sub ((diskAvg_measurable hf).comp measurable_fst)
          exact (integrable_of_bounded_prob ((unifC R_set).prod (stepLaw D₀)) (C := 2 * M) hm
            (fun q => (abs_sub _ _).trans
              ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₀ hf hb _)).trans (by linarith)))).integral_prod_left.norm
      _ = 4 * M * (a + 2) / D₀ := by simp
  · -- j = 1: depends on `(x, s₀, s₁)`.
    dsimp only [Dj] at *
    let X₁ : ℂ × (ℂ × ℝ) → ℂ := fun q =>
      q.1 + q.2.1 + Complex.exp (Complex.I * (q.2.2 : ℂ)) * stepVec H 0
    have hrew : ∫ ω, dFun ω ∂(pathMeasure R_set D₀ D₁ D₂) =
        ∫ x, (∫ s₀, (∫ p : ℂ × ℝ,
          (diskAvg a f (X₁ (x, s₀) + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₁ f (X₁ (x, s₀))) ∂(stepLaw D₁))
          ∂(stepLaw D₀)) ∂(unifC R_set) := by
      unfold pathMeasure at hdiff_int ⊢
      rw [MeasureTheory.integral_prod _ hdiff_int]
      congr 1; ext x
      have hx_int : Integrable (fun s => dFun (x, s)) ((stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂))) :=
        integrable_of_bounded_prob _ (C := 2 * M)
          (((diskAvg_measurable hf).comp ((measurable_vertexPos H 1 i).comp
            (measurable_const.prodMk measurable_id))).sub
           ((diskAvg_measurable hf).comp ((measurable_nodePos H 1).comp
            (measurable_const.prodMk measurable_id))))
          (fun s => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₁ hf hb _)).trans (by linarith)))
      rw [MeasureTheory.integral_prod _ hx_int]
      congr 1; ext s₀
      have hs0_int : Integrable (fun q => dFun (x, s₀, q)) ((stepLaw D₁).prod (stepLaw D₂)) :=
        integrable_of_bounded_prob _ (C := 2 * M)
          (((diskAvg_measurable hf).comp ((measurable_vertexPos H 1 i).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).sub
           ((diskAvg_measurable hf).comp ((measurable_nodePos H 1).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))))
          (fun q => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₁ hf hb _)).trans (by linarith)))
      rw [MeasureTheory.integral_prod _ hs0_int]
      congr 1; ext p
      simp [dFun, Dj, vertexPos, nodePos, stepY, stepθ, X₁]
    rw [hrew]
    let g₁ : ℂ × (ℂ × ℝ) → ℝ := fun q =>
      ∫ p : ℂ × ℝ,
        (diskAvg a f (X₁ q + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
          Graham.Spindle.vertices i) - diskAvg D₁ f (X₁ q)) ∂(stepLaw D₁)
    have hg₁_int : Integrable g₁ ((unifC R_set).prod (stepLaw D₀)) := by
      have hm : Measurable (fun r : (ℂ × (ℂ × ℝ)) × (ℂ × ℝ) =>
          diskAvg a f (X₁ r.1 + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₁ f (X₁ r.1)) := by
        have hX : Measurable (fun r : (ℂ × (ℂ × ℝ)) × (ℂ × ℝ) => X₁ r.1) := by
          dsimp only [X₁]; fun_prop
        have harg : Measurable (fun r : (ℂ × (ℂ × ℝ)) × (ℂ × ℝ) =>
            X₁ r.1 + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
              Graham.Spindle.vertices i) := by
          dsimp only [X₁]; fun_prop
        exact ((diskAvg_measurable hf).comp harg).sub ((diskAvg_measurable hf).comp hX)
      exact (integrable_of_bounded_prob (((unifC R_set).prod (stepLaw D₀)).prod (stepLaw D₁)) (C := 2 * M) hm
        (fun r => (abs_sub _ _).trans
          ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₁ hf hb _)).trans (by linarith)))).integral_prod_left
    change |∫ x, ∫ s₀, g₁ (x, s₀) ∂(stepLaw D₀) ∂(unifC R_set)| ≤ _
    rw [← MeasureTheory.integral_prod g₁ hg₁_int]
    calc |∫ q, g₁ q ∂((unifC R_set).prod (stepLaw D₀))|
        = ‖∫ q, g₁ q ∂((unifC R_set).prod (stepLaw D₀))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q, ‖g₁ q‖ ∂((unifC R_set).prod (stepLaw D₀)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℂ × (ℂ × ℝ), (4 * M * (a + 2) / D₁) ∂((unifC R_set).prod (stepLaw D₀)) :=
          integral_mono hg₁_int.norm (integrable_const _) (fun q => by
            rw [Real.norm_eq_abs]; exact hstep_bound (X₁ q))
      _ = 4 * M * (a + 2) / D₁ := by simp
  · -- j = 2: depends on `(x, s₀, s₁, s₂)`.
    dsimp only [Dj] at *
    let X₂ : ℂ × (ℂ × ℝ) × (ℂ × ℝ) → ℂ := fun q =>
      (q.1 + q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0) +
        q.2.2.1 + Complex.exp (Complex.I * (q.2.2.2 : ℂ)) * stepVec H 0
    let g₂ : ℂ × (ℂ × ℝ) × (ℂ × ℝ) → ℝ := fun q =>
      ∫ p : ℂ × ℝ,
        (diskAvg a f (X₂ q + p.1 + Complex.exp (Complex.I * (p.2 : ℂ)) *
          Graham.Spindle.vertices i) - diskAvg D₂ f (X₂ q)) ∂(stepLaw D₂)
    have hrew : ∫ ω, dFun ω ∂(pathMeasure R_set D₀ D₁ D₂) =
        ∫ x, (∫ s₀, (∫ s₁, g₂ (x, s₀, s₁) ∂(stepLaw D₁)) ∂(stepLaw D₀)) ∂(unifC R_set) := by
      unfold pathMeasure at hdiff_int ⊢
      rw [MeasureTheory.integral_prod _ hdiff_int]
      congr 1; ext x
      have hx_int : Integrable (fun s => dFun (x, s)) ((stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂))) :=
        integrable_of_bounded_prob _ (C := 2 * M)
          (((diskAvg_measurable hf).comp ((measurable_vertexPos H 2 i).comp
            (measurable_const.prodMk measurable_id))).sub
           ((diskAvg_measurable hf).comp ((measurable_nodePos H 2).comp
            (measurable_const.prodMk measurable_id))))
          (fun s => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₂ hf hb _)).trans (by linarith)))
      rw [MeasureTheory.integral_prod _ hx_int]
      congr 1; ext s₀
      have hs0_int : Integrable (fun q => dFun (x, s₀, q)) ((stepLaw D₁).prod (stepLaw D₂)) :=
        integrable_of_bounded_prob _ (C := 2 * M)
          (((diskAvg_measurable hf).comp ((measurable_vertexPos H 2 i).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).sub
           ((diskAvg_measurable hf).comp ((measurable_nodePos H 2).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))))
          (fun q => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₂ hf hb _)).trans (by linarith)))
      rw [MeasureTheory.integral_prod _ hs0_int]
      rfl
    rw [hrew]
    let μPre : Measure (ℂ × (ℂ × ℝ) × (ℂ × ℝ)) :=
      (unifC R_set).prod ((stepLaw D₀).prod (stepLaw D₁))
    have : IsProbabilityMeasure μPre := by dsimp only [μPre]; infer_instance
    have hg₂_int : Integrable g₂ μPre := by
      have hm : Measurable (fun r : (ℂ × (ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) =>
          diskAvg a f (X₂ r.1 + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
            Graham.Spindle.vertices i) - diskAvg D₂ f (X₂ r.1)) := by
        have hX : Measurable (fun r : (ℂ × (ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) => X₂ r.1) := by
          dsimp only [X₂]; fun_prop
        have harg : Measurable (fun r : (ℂ × (ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) =>
            X₂ r.1 + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
              Graham.Spindle.vertices i) := by
          dsimp only [X₂]; fun_prop
        exact ((diskAvg_measurable hf).comp harg).sub ((diskAvg_measurable hf).comp hX)
      exact (integrable_of_bounded_prob (μPre.prod (stepLaw D₂)) (C := 2 * M) hm
        (fun r => (abs_sub _ _).trans
          ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₂ hf hb _)).trans (by linarith)))).integral_prod_left
    have hpack : ∫ x, (∫ s₀, (∫ s₁, g₂ (x, s₀, s₁) ∂(stepLaw D₁)) ∂(stepLaw D₀)) ∂(unifC R_set) =
        ∫ q, g₂ q ∂μPre := by
      dsimp only [μPre]
      rw [MeasureTheory.integral_prod g₂ hg₂_int]
      congr 1; ext x
      have hx_int : Integrable (fun q => g₂ (x, q)) ((stepLaw D₀).prod (stepLaw D₁)) := by
        have hm : Measurable (fun r : ((ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) =>
            diskAvg a f (X₂ (x, r.1) + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
              Graham.Spindle.vertices i) - diskAvg D₂ f (X₂ (x, r.1))) := by
          have hX : Measurable (fun r : ((ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) => X₂ (x, r.1)) := by
            dsimp only [X₂]; fun_prop
          have harg : Measurable (fun r : ((ℂ × ℝ) × (ℂ × ℝ)) × (ℂ × ℝ) =>
              X₂ (x, r.1) + r.2.1 + Complex.exp (Complex.I * (r.2.2 : ℂ)) *
                Graham.Spindle.vertices i) := by
            dsimp only [X₂]; fun_prop
          exact ((diskAvg_measurable hf).comp harg).sub ((diskAvg_measurable hf).comp hX)
        exact (integrable_of_bounded_prob (((stepLaw D₀).prod (stepLaw D₁)).prod (stepLaw D₂)) (C := 2 * M) hm
          (fun r => (abs_sub _ _).trans
            ((add_le_add (abs_diskAvg_le ha hf hb _) (abs_diskAvg_le hD₂ hf hb _)).trans (by linarith)))).integral_prod_left
      rw [MeasureTheory.integral_prod (fun q => g₂ (x, q)) hx_int]
    rw [hpack]
    calc |∫ q, g₂ q ∂μPre|
        = ‖∫ q, g₂ q ∂μPre‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q, ‖g₂ q‖ ∂μPre := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℂ × (ℂ × ℝ) × (ℂ × ℝ), (4 * M * (a + 2) / D₂) ∂μPre :=
          integral_mono hg₂_int.norm (integrable_const _) (fun q => by
            rw [Real.norm_eq_abs]; exact hstep_bound (X₂ q))
      _ = 4 * M * (a + 2) / D₂ := by simp

/-- Bad-set Plancherel step bound along any stage `j : Fin 3` and edge `e : Fin 11` (Bound 4c). -/
lemma integral_pathMeasure_bad_hit_le
    {H η D₀ D₁ D₂ D : ℝ} (hH : 100 ≤ H) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hD₀_pos : 0 < D₀) (hD₁_pos : 0 < D₁) (hD₂_pos : 0 < D₂) (hD_pos : 0 < D)
    (hD₀_le : D₀ ≤ H) (hD₁_le : D₁ ≤ H) (hD₂_le : D₂ ≤ H) (hD_le : D ≤ H)
    {R_set B_set : Set ℂ} (hRm : MeasurableSet R_set) (hRsub : R_set ⊆ Metric.ball (0 : ℂ) H)
    (hRvol : MeasureTheory.volume.real R_set = (η / 3) * (Real.pi * H ^ 2))
    (hBm : MeasurableSet B_set)
    (hB_sparse : ∀ x₀ : ℂ, MeasureTheory.volume.real (B_set ∩ Metric.ball x₀ H) ≤ η * (Real.pi * H ^ 2))
    (j : Fin 3) (e : Fin 11) :
    ∫ ω, diskAvg D (fun z => if z ∈ B_set then (1 : ℝ) else 0) (childPos H ω j e)
        ∂(pathMeasure R_set D₀ D₁ D₂) ≤ C_bad * η ^ ((1 : ℝ) / 5) := by
  have hHpos : 0 < H := by linarith
  have hRtop : MeasureTheory.volume R_set ≠ ∞ := ((measure_mono hRsub).trans_lt measure_ball_lt_top).ne
  have hR0 : MeasureTheory.volume R_set ≠ 0 := by
    intro h
    have h1 : MeasureTheory.volume.real R_set = 0 := by simp [Measure.real_def, h]
    rw [hRvol] at h1
    have hpos : 0 < (η / 3) * (Real.pi * H ^ 2) := by positivity
    linarith
  have := isProbabilityMeasure_unifC hR0 hRtop
  have := isProbabilityMeasure_unifBall hD₀_pos
  have := isProbabilityMeasure_unifBall hD₁_pos
  have := isProbabilityMeasure_unifBall hD₂_pos
  have := isProbabilityMeasure_unifBall hD_pos
  have := isProbabilityMeasure_stepLaw hD₀_pos
  have := isProbabilityMeasure_stepLaw hD₁_pos
  have := isProbabilityMeasure_stepLaw hD₂_pos
  have := isProbabilityMeasure_pathMeasure hR0 hRtop hD₀_pos hD₁_pos hD₂_pos
  let indB : ℂ → ℝ := fun z => if z ∈ B_set then 1 else 0
  have hindB_m : Measurable indB := Measurable.ite hBm measurable_const measurable_const
  have hindB_bd : ∀ z, |indB z| ≤ 1 := fun z => by dsimp only [indB]; split_ifs <;> norm_num
  -- Core circle-step bound for any `w` with `‖w‖ ≤ 8 H`:
  have hcircle : ∀ w : ℂ, ‖w‖ ≤ 8 * H →
      ∫ θ, (∫ x, indB (x + w + Complex.exp (Complex.I * (θ : ℂ)) * stepVec H e) ∂(unifC R_set))
        ∂unifAngle ≤ C_bad * η ^ ((1 : ℝ) / 5) := by
    intro w hw
    set ρ : ℝ := ‖stepVec H e‖
    set φ : ℝ := Complex.arg (stepVec H e)
    obtain ⟨hρ_lo, hρ_hi⟩ := stepVec_norm_bounds hH e
    have hsv_eq : stepVec H e = (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
      complex_eq_norm_mul_exp_I_arg (stepVec H e)
    have hinner_rew : ∀ θ : ℝ,
        (∫ x, indB (x + w + Complex.exp (Complex.I * (θ : ℂ)) * stepVec H e) ∂(unifC R_set)) =
        (MeasureTheory.volume.real R_set)⁻¹ *
          ∫ x in R_set, indB (x + w + (ρ : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))) := by
      intro θ
      rw [integral_unifC]
      congr 1
      refine setIntegral_congr_fun hRm fun x _ => ?_
      congr 1
      conv_lhs => rw [hsv_eq]
      rw [show Complex.exp (Complex.I * (θ : ℂ)) * ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
          (ρ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) by ring,
        ← Complex.exp_add]
      congr 3; push_cast; ring
    simp_rw [hinner_rew]
    rw [integral_const_mul, integral_unifAngle]
    let psi : ℝ → ℝ := fun u =>
      ∫ x in R_set, indB (x + w + (ρ : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
    have hpsi_per : Function.Periodic psi (2 * Real.pi) := fun u => by
      dsimp only [psi]
      refine setIntegral_congr_fun hRm fun x _ => ?_
      rw [exp_I_add_two_pi]
    change (MeasureTheory.volume.real R_set)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), psi (θ + φ)) ≤ _
    rw [setIntegral_Ioo_two_pi_add hpsi_per φ, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hbd := bad_set_circle_step_bound (by linarith : (2 : ℝ) ≤ H) hη0 hη1
      hRm hRsub hRvol hBm hB_sparse w hw hρ_lo hρ_hi
    calc (MeasureTheory.volume.real R_set)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), psi θ)
        = (1 / MeasureTheory.volume.real R_set) * (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), psi θ := by
            rw [one_div, one_div, mul_assoc]
      _ ≤ C_bad * η ^ ((1 : ℝ) / 5) := hbd
  -- Expand `diskAvg D indB` as `∫ z, indB (... + z) ∂(unifBall D)` and swap `z` outside `ω`.
  change ∫ ω, diskAvg D indB (childPos H ω j e) ∂(pathMeasure R_set D₀ D₁ D₂) ≤ _
  have hrew_D : ∀ ω : PathOmega,
      diskAvg D indB (childPos H ω j e) = ∫ z, indB (childPos H ω j e + z) ∂(unifBall D) :=
    fun ω => (integral_unifBall_add_eq_diskAvg hD_pos indB (childPos H ω j e)).symm
  simp_rw [hrew_D]
  have hprod_int : Integrable (fun p : PathOmega × ℂ => indB (childPos H p.1 j e + p.2))
      ((pathMeasure R_set D₀ D₁ D₂).prod (unifBall D)) :=
    integrable_of_bounded_prob _
      (hindB_m.comp (((measurable_childPos H j e).comp measurable_fst).add measurable_snd))
      (fun p => hindB_bd _)
  rw [MeasureTheory.integral_integral_swap hprod_int]
  -- Bound the inner `ω`-integral for a.e. `z ∈ B(0, D)`.
  have hz_bound : ∀ z ∈ Metric.ball (0 : ℂ) D,
      ∫ ω, indB (childPos H ω j e + z) ∂(pathMeasure R_set D₀ D₁ D₂) ≤
        C_bad * η ^ ((1 : ℝ) / 5) := by
    intro z hz
    have hzn : ‖z‖ < H := by
      have : ‖z‖ < D := by simpa [mem_ball, dist_zero_right] using hz
      linarith
    have hω_int : Integrable (fun ω => indB (childPos H ω j e + z)) (pathMeasure R_set D₀ D₁ D₂) :=
      integrable_of_bounded_prob _ (hindB_m.comp ((measurable_childPos H j e).add measurable_const))
        (fun ω => hindB_bd _)
    let μTail : Measure ((ℂ × ℝ) × (ℂ × ℝ) × (ℂ × ℝ)) :=
      (stepLaw D₀).prod ((stepLaw D₁).prod (stepLaw D₂))
    have : IsProbabilityMeasure μTail := by dsimp only [μTail]; infer_instance
    -- Swap `x = ω.1` inside `μTail`.
    change ∫ ω, indB (childPos H ω j e + z) ∂((unifC R_set).prod μTail) ≤ _
    rw [MeasureTheory.integral_prod_symm _ hω_int]
    have hexp1 : ∀ α : ℝ, ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := fun α => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsv : ‖stepVec H 0‖ = H := stepVec_zero_norm hHpos
    -- Collapse unused factors and integrate `θ_j` around `x` for each `j ∈ {0, 1, 2}`.
    fin_cases j
    · -- j = 0: `childPos H (x, s) 0 e + z = x + (s.1.1 + z) + e^{i s.1.2} stepVec H e`.
      change ∫ s, (∫ x, indB (childPos H (x, s) 0 e + z) ∂(unifC R_set)) ∂μTail ≤ _
      change Integrable (fun ω => indB (childPos H ω 0 e + z)) (pathMeasure R_set D₀ D₁ D₂) at hω_int
      have hdrop : ∫ s, (∫ x, indB (childPos H (x, s) 0 e + z) ∂(unifC R_set)) ∂μTail =
          ∫ y₀, (∫ θ₀, (∫ x, indB (x + (y₀ + z) + Complex.exp (Complex.I * (θ₀ : ℂ)) * stepVec H e)
            ∂(unifC R_set)) ∂unifAngle) ∂(unifBall D₀) := by
        dsimp only [μTail]
        rw [MeasureTheory.integral_prod _ hω_int.integral_prod_right]
        have hinner0 : ∀ p : ℂ × ℝ,
            ∫ q : (ℂ × ℝ) × (ℂ × ℝ), (∫ x, indB (childPos H (x, p, q) 0 e + z) ∂(unifC R_set))
              ∂((stepLaw D₁).prod (stepLaw D₂)) =
            ∫ x, indB (x + (p.1 + z) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
              ∂(unifC R_set) := by
          intro p
          have heq : ∀ q : (ℂ × ℝ) × (ℂ × ℝ),
              (∫ x, indB (childPos H (x, p, q) 0 e + z) ∂(unifC R_set)) =
              ∫ x, indB (x + (p.1 + z) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
                ∂(unifC R_set) := fun q => by
            congr 1; ext x; congr 1
            simp only [childPos, nodePos, stepY, stepθ]; ring
          simp_rw [heq]
          simp
        simp_rw [hinner0]
        unfold stepLaw
        have hp_int : Integrable (fun p : ℂ × ℝ =>
            ∫ x, indB (x + (p.1 + z) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ((unifBall D₀).prod unifAngle) := by
          have hm : Measurable (fun r : (ℂ × ℝ) × ℂ =>
              indB (r.2 + (r.1.1 + z) + Complex.exp (Complex.I * (r.1.2 : ℂ)) * stepVec H e)) :=
            hindB_m.comp (by fun_prop)
          exact (integrable_of_bounded_prob (((unifBall D₀).prod unifAngle).prod (unifC R_set)) hm
            (fun r => hindB_bd _)).integral_prod_left
        rw [MeasureTheory.integral_prod _ hp_int]
      rw [hdrop]
      have hy0_int : Integrable (fun y₀ =>
          ∫ θ₀, (∫ x, indB (x + (y₀ + z) + Complex.exp (Complex.I * (θ₀ : ℂ)) * stepVec H e)
            ∂(unifC R_set)) ∂unifAngle) (unifBall D₀) := by
        have hm : Measurable (fun r : (ℂ × ℝ) × ℂ =>
            indB (r.2 + (r.1.1 + z) + Complex.exp (Complex.I * (r.1.2 : ℂ)) * stepVec H e)) :=
          hindB_m.comp (by fun_prop)
        exact (integrable_of_bounded_prob (((unifBall D₀).prod unifAngle).prod (unifC R_set)) hm
          (fun r => hindB_bd _)).integral_prod_left.integral_prod_left
      calc ∫ y₀, (∫ θ₀, (∫ x, indB (x + (y₀ + z) + Complex.exp (Complex.I * (θ₀ : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ∂unifAngle) ∂(unifBall D₀)
          ≤ ∫ _ : ℂ, (C_bad * η ^ ((1 : ℝ) / 5)) ∂(unifBall D₀) := by
            refine integral_mono_ae hy0_int (integrable_const _) ?_
            filter_upwards [ae_mem_unifBall D₀] with y₀ hy₀
            have hy0n : ‖y₀‖ < H := by
              have : ‖y₀‖ < D₀ := by simpa [mem_ball, dist_zero_right] using hy₀
              linarith
            exact hcircle (y₀ + z) ((norm_add_le _ _).trans (by linarith))
        _ = C_bad * η ^ ((1 : ℝ) / 5) := by simp
    · -- j = 1: `childPos H (x, s₀, (y₁, θ₁), s₂) 1 e + z = x + w(s₀, y₁, z) + e^{i θ₁} stepVec H e`.
      change ∫ s, (∫ x, indB (childPos H (x, s) 1 e + z) ∂(unifC R_set)) ∂μTail ≤ _
      change Integrable (fun ω => indB (childPos H ω 1 e + z)) (pathMeasure R_set D₀ D₁ D₂) at hω_int
      let w₁ : (ℂ × ℝ) × ℂ → ℂ := fun q =>
        q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 + q.2 + z
      have hdrop : ∫ s, (∫ x, indB (childPos H (x, s) 1 e + z) ∂(unifC R_set)) ∂μTail =
          ∫ q : (ℂ × ℝ) × ℂ,
            (∫ θ₁, (∫ x, indB (x + w₁ q + Complex.exp (Complex.I * (θ₁ : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ∂unifAngle) ∂((stepLaw D₀).prod (unifBall D₁)) := by
        have hq_int : Integrable (fun r : ((ℂ × ℝ) × ℂ) × ℝ =>
            ∫ x, indB (x + w₁ r.1 + Complex.exp (Complex.I * (r.2 : ℂ)) * stepVec H e)
              ∂(unifC R_set)) (((stepLaw D₀).prod (unifBall D₁)).prod unifAngle) := by
          have hm : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ =>
              indB (t.2 + w₁ t.1.1 + Complex.exp (Complex.I * (t.1.2 : ℂ)) * stepVec H e)) := by
            have hw1m : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ => w₁ t.1.1) := by
              dsimp only [w₁]; fun_prop
            exact hindB_m.comp (by fun_prop)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left
        rw [MeasureTheory.integral_prod _ hq_int.integral_prod_left]
        dsimp only [μTail]
        rw [MeasureTheory.integral_prod _ hω_int.integral_prod_right]
        congr 1; ext s₀
        have hs0_int : Integrable (fun q => ∫ x, indB (childPos H (x, s₀, q) 1 e + z) ∂(unifC R_set))
            ((stepLaw D₁).prod (stepLaw D₂)) := by
          have hm : Measurable (fun t : ((ℂ × ℝ) × (ℂ × ℝ)) × ℂ =>
              indB (childPos H (t.2, s₀, t.1) 1 e + z)) :=
            hindB_m.comp (((measurable_childPos H 1 e).comp
              (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).add measurable_const)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left
        rw [MeasureTheory.integral_prod _ hs0_int]
        have hdrop2 : ∀ p : ℂ × ℝ,
            ∫ s₂, (∫ x, indB (childPos H (x, s₀, p, s₂) 1 e + z) ∂(unifC R_set)) ∂(stepLaw D₂) =
            ∫ x, indB (x + w₁ (s₀, p.1) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
              ∂(unifC R_set) := by
          intro p
          have heq : ∀ s₂ : ℂ × ℝ,
              (∫ x, indB (childPos H (x, s₀, p, s₂) 1 e + z) ∂(unifC R_set)) =
              ∫ x, indB (x + w₁ (s₀, p.1) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
                ∂(unifC R_set) := fun s₂ => by
            congr 1; ext x; congr 1
            simp only [childPos, nodePos, stepY, stepθ, w₁]; ring
          simp_rw [heq]; simp
        simp_rw [hdrop2]
        unfold stepLaw
        have hp_int : Integrable (fun p : ℂ × ℝ =>
            ∫ x, indB (x + w₁ (s₀, p.1) + Complex.exp (Complex.I * (p.2 : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ((unifBall D₁).prod unifAngle) := by
          have hm : Measurable (fun t : (ℂ × ℝ) × ℂ =>
              indB (t.2 + w₁ (s₀, t.1.1) + Complex.exp (Complex.I * (t.1.2 : ℂ)) * stepVec H e)) := by
            have hw1m : Measurable (fun t : (ℂ × ℝ) × ℂ => w₁ (s₀, t.1.1)) := by
              dsimp only [w₁]; fun_prop
            exact hindB_m.comp (by fun_prop)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left
        rw [MeasureTheory.integral_prod _ hp_int]
      rw [hdrop]
      have hq_int : Integrable (fun q : (ℂ × ℝ) × ℂ =>
          ∫ θ₁, (∫ x, indB (x + w₁ q + Complex.exp (Complex.I * (θ₁ : ℂ)) * stepVec H e)
            ∂(unifC R_set)) ∂unifAngle) ((stepLaw D₀).prod (unifBall D₁)) := by
        have hm : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ =>
            indB (t.2 + w₁ t.1.1 + Complex.exp (Complex.I * (t.1.2 : ℂ)) * stepVec H e)) := by
          have hw1m : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ => w₁ t.1.1) := by
            dsimp only [w₁]; fun_prop
          exact hindB_m.comp (by fun_prop)
        exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left.integral_prod_left
      have hae_q : ∀ᵐ q ∂((stepLaw D₀).prod (unifBall D₁)),
          q.1.1 ∈ Metric.ball (0 : ℂ) D₀ ∧ q.2 ∈ Metric.ball (0 : ℂ) D₁ := by
        have h0 : ∀ᵐ q ∂((stepLaw D₀).prod (unifBall D₁)), q.1.1 ∈ Metric.ball (0 : ℂ) D₀ :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₀))
        have h1 : ∀ᵐ q ∂((stepLaw D₀).prod (unifBall D₁)), q.2 ∈ Metric.ball (0 : ℂ) D₁ :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_mem_unifBall D₁)
        filter_upwards [h0, h1] with q hq0 hq1 using ⟨hq0, hq1⟩
      calc ∫ q, (∫ θ₁, (∫ x, indB (x + w₁ q + Complex.exp (Complex.I * (θ₁ : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ∂unifAngle) ∂((stepLaw D₀).prod (unifBall D₁))
          ≤ ∫ _ : (ℂ × ℝ) × ℂ, (C_bad * η ^ ((1 : ℝ) / 5)) ∂((stepLaw D₀).prod (unifBall D₁)) := by
            refine integral_mono_ae hq_int (integrable_const _) ?_
            filter_upwards [hae_q] with q ⟨hq0, hq1⟩
            have h0n : ‖q.1.1‖ < H := by
              have : ‖q.1.1‖ < D₀ := by simpa [mem_ball, dist_zero_right] using hq0
              linarith
            have h1n : ‖q.2‖ < H := by
              have : ‖q.2‖ < D₁ := by simpa [mem_ball, dist_zero_right] using hq1
              linarith
            have hw1_le : ‖w₁ q‖ ≤ 8 * H := by
              dsimp only [w₁]
              calc ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 + q.2 + z‖
                  ≤ ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 + q.2‖ + ‖z‖ :=
                    norm_add_le _ _
                _ ≤ (‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖ + ‖q.2‖) + ‖z‖ := by
                    gcongr; exact norm_add_le _ _
                _ ≤ ((‖q.1.1‖ + ‖Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖) + ‖q.2‖) + ‖z‖ := by
                    gcongr; exact norm_add_le _ _
                _ = ‖q.1.1‖ + H + ‖q.2‖ + ‖z‖ := by rw [norm_mul, hexp1, one_mul, hsv]
                _ ≤ 8 * H := by linarith
            exact hcircle (w₁ q) hw1_le
        _ = C_bad * η ^ ((1 : ℝ) / 5) := by simp
    · -- j = 2: `childPos H (x, s₀, s₁, (y₂, θ₂)) 2 e + z = x + w₂(s₀, s₁, y₂) + e^{i θ₂} stepVec H e`.
      change ∫ s, (∫ x, indB (childPos H (x, s) 2 e + z) ∂(unifC R_set)) ∂μTail ≤ _
      change Integrable (fun ω => indB (childPos H ω 2 e + z)) (pathMeasure R_set D₀ D₁ D₂) at hω_int
      let w₂ : (ℂ × ℝ) × (ℂ × ℝ) × ℂ → ℂ := fun q =>
        (q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0) +
          q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0 + q.2.2 + z
      let μPre2 : Measure ((ℂ × ℝ) × (ℂ × ℝ) × ℂ) :=
        (stepLaw D₀).prod ((stepLaw D₁).prod (unifBall D₂))
      have : IsProbabilityMeasure μPre2 := by dsimp only [μPre2]; infer_instance
      have hq_int : Integrable (fun q : (ℂ × ℝ) × (ℂ × ℝ) × ℂ =>
          ∫ θ₂, (∫ x, indB (x + w₂ q + Complex.exp (Complex.I * (θ₂ : ℂ)) * stepVec H e)
            ∂(unifC R_set)) ∂unifAngle) μPre2 := by
        have hm : Measurable (fun t : (((ℂ × ℝ) × (ℂ × ℝ) × ℂ) × ℝ) × ℂ =>
            indB (t.2 + w₂ t.1.1 + Complex.exp (Complex.I * (t.1.2 : ℂ)) * stepVec H e)) := by
          have hw2m : Measurable (fun t : (((ℂ × ℝ) × (ℂ × ℝ) × ℂ) × ℝ) × ℂ => w₂ t.1.1) := by
            dsimp only [w₂]; fun_prop
          exact hindB_m.comp (by fun_prop)
        exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left.integral_prod_left
      have hdrop : ∫ s, (∫ x, indB (childPos H (x, s) 2 e + z) ∂(unifC R_set)) ∂μTail =
          ∫ q, (∫ θ₂, (∫ x, indB (x + w₂ q + Complex.exp (Complex.I * (θ₂ : ℂ)) * stepVec H e)
            ∂(unifC R_set)) ∂unifAngle) ∂μPre2 := by
        dsimp only [μTail, μPre2]
        rw [MeasureTheory.integral_prod _ hω_int.integral_prod_right,
          MeasureTheory.integral_prod _ hq_int]
        congr 1; ext s₀
        have hs0_L : Integrable (fun q => ∫ x, indB (childPos H (x, s₀, q) 2 e + z) ∂(unifC R_set))
            ((stepLaw D₁).prod (stepLaw D₂)) := by
          have hm : Measurable (fun t : ((ℂ × ℝ) × (ℂ × ℝ)) × ℂ =>
              indB (childPos H (t.2, s₀, t.1) 2 e + z)) :=
            hindB_m.comp (((measurable_childPos H 2 e).comp
              (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).add measurable_const)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left
        have hs0_R : Integrable (fun q : (ℂ × ℝ) × ℂ =>
            ∫ θ₂, (∫ x, indB (x + w₂ (s₀, q) + Complex.exp (Complex.I * (θ₂ : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ∂unifAngle) ((stepLaw D₁).prod (unifBall D₂)) := by
          have hm : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ =>
              indB (t.2 + w₂ (s₀, t.1.1) + Complex.exp (Complex.I * (t.1.2 : ℂ)) * stepVec H e)) := by
            have hw2m : Measurable (fun t : (((ℂ × ℝ) × ℂ) × ℝ) × ℂ => w₂ (s₀, t.1.1)) := by
              dsimp only [w₂]; fun_prop
            exact hindB_m.comp (by fun_prop)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left.integral_prod_left
        rw [MeasureTheory.integral_prod _ hs0_L, MeasureTheory.integral_prod _ hs0_R]
        congr 1; ext s₁
        unfold stepLaw
        have hs1_int : Integrable (fun p : ℂ × ℝ =>
            ∫ x, indB (childPos H (x, s₀, s₁, p) 2 e + z) ∂(unifC R_set))
            ((unifBall D₂).prod unifAngle) := by
          have hm : Measurable (fun t : (ℂ × ℝ) × ℂ =>
              indB (childPos H (t.2, s₀, s₁, t.1) 2 e + z)) :=
            hindB_m.comp (((measurable_childPos H 2 e).comp
              (measurable_snd.prodMk (measurable_const.prodMk
                (measurable_const.prodMk measurable_fst)))).add measurable_const)
          exact (integrable_of_bounded_prob _ hm (fun t => hindB_bd _)).integral_prod_left
        rw [MeasureTheory.integral_prod _ hs1_int]
        congr 1; ext y₂; congr 1; ext θ₂; congr 1; ext x; congr 1
        simp only [childPos, nodePos, stepY, stepθ, w₂]; ring
      rw [hdrop]
      have hae_q : ∀ᵐ q ∂μPre2,
          q.1.1 ∈ Metric.ball (0 : ℂ) D₀ ∧ q.2.1.1 ∈ Metric.ball (0 : ℂ) D₁ ∧
            q.2.2 ∈ Metric.ball (0 : ℂ) D₂ := by
        have h0 : ∀ᵐ q ∂μPre2, q.1.1 ∈ Metric.ball (0 : ℂ) D₀ :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₀))
        have h1 : ∀ᵐ q ∂μPre2, q.2.1.1 ∈ Metric.ball (0 : ℂ) D₁ :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_mem_unifBall D₁)))
        have h2 : ∀ᵐ q ∂μPre2, q.2.2 ∈ Metric.ball (0 : ℂ) D₂ :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_mem_unifBall D₂))
        filter_upwards [h0, h1, h2] with q hq0 hq1 hq2 using ⟨hq0, hq1, hq2⟩
      calc ∫ q, (∫ θ₂, (∫ x, indB (x + w₂ q + Complex.exp (Complex.I * (θ₂ : ℂ)) * stepVec H e)
              ∂(unifC R_set)) ∂unifAngle) ∂μPre2
          ≤ ∫ _ : (ℂ × ℝ) × (ℂ × ℝ) × ℂ, (C_bad * η ^ ((1 : ℝ) / 5)) ∂μPre2 := by
            refine integral_mono_ae hq_int (integrable_const _) ?_
            filter_upwards [hae_q] with q ⟨hq0, hq1, hq2⟩
            have h0n : ‖q.1.1‖ < H := by
              have : ‖q.1.1‖ < D₀ := by simpa [mem_ball, dist_zero_right] using hq0
              linarith
            have h1n : ‖q.2.1.1‖ < H := by
              have : ‖q.2.1.1‖ < D₁ := by simpa [mem_ball, dist_zero_right] using hq1
              linarith
            have h2n : ‖q.2.2‖ < H := by
              have : ‖q.2.2‖ < D₂ := by simpa [mem_ball, dist_zero_right] using hq2
              linarith
            have hw2_le : ‖w₂ q‖ ≤ 8 * H := by
              dsimp only [w₂]
              have ha : ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖ < 2 * H := by
                calc ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖
                    ≤ ‖q.1.1‖ + ‖Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖ :=
                      norm_add_le _ _
                  _ = ‖q.1.1‖ + H := by rw [norm_mul, hexp1, one_mul, hsv]
                  _ < 2 * H := by linarith
              have hb : ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 +
                  q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0‖ < 4 * H := by
                calc ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 +
                      q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0‖
                    ≤ ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 + q.2.1.1‖ +
                      ‖Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0‖ := norm_add_le _ _
                  _ ≤ (‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0‖ + ‖q.2.1.1‖) + H := by
                      rw [norm_mul, hexp1, one_mul, hsv]; gcongr; exact norm_add_le _ _
                  _ < 4 * H := by linarith
              calc ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 +
                    q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0 + q.2.2 + z‖
                  ≤ ‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 +
                      q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0 + q.2.2‖ + ‖z‖ :=
                    norm_add_le _ _
                _ ≤ (‖q.1.1 + Complex.exp (Complex.I * (q.1.2 : ℂ)) * stepVec H 0 +
                      q.2.1.1 + Complex.exp (Complex.I * (q.2.1.2 : ℂ)) * stepVec H 0‖ + ‖q.2.2‖) + ‖z‖ := by
                    gcongr; exact norm_add_le _ _
                _ ≤ 8 * H := by linarith
            exact hcircle (w₂ q) hw2_le
        _ = C_bad * η ^ ((1 : ℝ) / 5) := by simp
  -- Average `hz_bound` over `z ~ unifBall D`.
  calc ∫ z, (∫ ω, indB (childPos H ω j e + z) ∂(pathMeasure R_set D₀ D₁ D₂)) ∂(unifBall D)
      ≤ ∫ _ : ℂ, (C_bad * η ^ ((1 : ℝ) / 5)) ∂(unifBall D) := by
        refine integral_mono_ae hprod_int.integral_prod_right (integrable_const _) ?_
        filter_upwards [ae_mem_unifBall D] with z hz
        exact hz_bound z hz
    _ = C_bad * η ^ ((1 : ℝ) / 5) := by simp

/-! ### 4. Root selection, earlier dyadic scale, and fixed-`η` extraction -/

/-- Pigeonhole on `Fin 3` + `exists_subset_ball_measure_eq`: pick a colour `c0 : Fin 3` and
a measurable root set `R_set ⊆ badSetCol c0 ∩ B(0, H)` of exact measure `(η / 3) π H²`. -/
lemma exists_root_set {H δ s η : ℝ} (hH : 0 < H) (hη : 0 < η)
    {c : ℂ → Fin 3} (hc : Measurable c)
    (hbad : η * (Real.pi * H ^ 2) ≤ MeasureTheory.volume.real (badSet H δ c s ∩ Metric.ball (0 : ℂ) H)) :
    ∃ (c0 : Fin 3) (R_set : Set ℂ),
      MeasurableSet R_set ∧ R_set ⊆ badSetCol H δ c s c0 ∩ Metric.ball (0 : ℂ) H ∧
      MeasureTheory.volume.real R_set = (η / 3) * (Real.pi * H ^ 2) := by
  have hcol : ∃ c0 : Fin 3,
      (η / 3) * (Real.pi * H ^ 2) ≤
        MeasureTheory.volume.real (badSetCol H δ c s c0 ∩ Metric.ball (0 : ℂ) H) := by
    by_contra hno
    push Not at hno
    have hunion : badSet H δ c s ∩ Metric.ball (0 : ℂ) H ⊆
        ⋃ col ∈ (Finset.univ : Finset (Fin 3)), (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) := by
      intro x ⟨hxB, hxball⟩
      rw [badSet_eq_iUnion_badSetCol, mem_iUnion] at hxB
      obtain ⟨col, hcolx⟩ := hxB
      exact Set.mem_iUnion₂.mpr ⟨col, Finset.mem_univ col, hcolx, hxball⟩
    have hfin : ∀ col ∈ (Finset.univ : Finset (Fin 3)),
        MeasureTheory.volume (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) ≠ ∞ :=
      fun col _ => ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hle_enn : MeasureTheory.volume (badSet H δ c s ∩ Metric.ball (0 : ℂ) H) ≤
        ∑ col : Fin 3, MeasureTheory.volume (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) :=
      (measure_mono hunion).trans (measure_biUnion_finset_le _ _)
    have hfin_sum : ∑ col : Fin 3, MeasureTheory.volume (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun col hp => (hfin col hp).lt_top).ne
    have hle_real : MeasureTheory.volume.real (badSet H δ c s ∩ Metric.ball (0 : ℂ) H) ≤
        ∑ col : Fin 3, MeasureTheory.volume.real (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) := by
      calc MeasureTheory.volume.real (badSet H δ c s ∩ Metric.ball (0 : ℂ) H)
          ≤ (∑ col : Fin 3, MeasureTheory.volume (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H)).toReal :=
            ENNReal.toReal_mono hfin_sum hle_enn
        _ = ∑ col : Fin 3, MeasureTheory.volume.real (badSetCol H δ c s col ∩ Metric.ball (0 : ℂ) H) := by
            rw [ENNReal.toReal_sum hfin]; rfl
    rw [Fin.sum_univ_three] at hle_real
    linarith [hno 0, hno 1, hno 2]
  obtain ⟨c0, hc0⟩ := hcol
  have hm : MeasurableSet (badSetCol H δ c s c0 ∩ Metric.ball (0 : ℂ) H) :=
    (measurableSet_badSetCol hc c0).inter measurableSet_ball
  obtain ⟨R_set, hRm, hRsub, hRvol⟩ :=
    exists_subset_ball_measure_eq hH hm inter_subset_right (by positivity) hc0
  exact ⟨c0, R_set, hRm, hRsub, hRvol⟩

/-- Selection of an earlier dyadic list scale `s' = H⁻¹ 2^(-k)` satisfying `s < s' ≤ d * H^(-1/4)`
for `j ∈ {1, 2, 3}`. -/
lemma exists_earlier_dyadic_scale {H s β : ℝ} (hH : 100 ≤ H) (hβ : β ∈ Ioo ((1 : ℝ) / 4) (1 / 2))
    (hs0 : 0 < s) (hs_lt : s < H ^ (-(5 : ℝ))) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    ∃ k : ℕ,
      let s' : ℝ := H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))
      s < s' ∧ s' ≤ stageD H s β j * H ^ (-(1 : ℝ) / 4) := by
  have hHpos : 0 < H := by linarith
  have hH1 : 1 < H := by linarith
  set t : ℝ := stageD H s β j * H ^ (-(1 : ℝ) / 4)
  have ht_pos : 0 < t := by
    dsimp only [t, stageD]; positivity
  -- Lower bound: `2 * s < t`.
  have h2s_lt : 2 * s < t := by
    have hpow_eq : t = s * H ^ ((j : ℝ) - β - 1 / 4) := by
      dsimp only [t, stageD]
      rw [← Real.rpow_natCast H j]
      have h1 : H ^ (j : ℝ) * (s * H ^ (-β)) * H ^ (-(1 : ℝ) / 4) =
          s * (H ^ (j : ℝ) * H ^ (-β) * H ^ (-(1 : ℝ) / 4)) := by ring
      rw [h1, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
      congr 2; ring
    have hexp : (1 : ℝ) / 4 ≤ (j : ℝ) - β - 1 / 4 := by
      have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith [hβ.2]
    have h2_lt_H14 : (2 : ℝ) < H ^ ((1 : ℝ) / 4) := by
      have h16 : (2 : ℝ) ^ (4 : ℕ) < H := by norm_num; linarith
      have h4 : (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      exact Real.rpow_lt_rpow (by positivity) h16 (by norm_num)
    have hH_ge : H ^ ((1 : ℝ) / 4) ≤ H ^ ((j : ℝ) - β - 1 / 4) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le hexp
    rw [hpow_eq]
    nlinarith
  -- Upper bound: `t < H ^ (-1)`.
  have ht_lt : t < H ^ (-(1 : ℝ)) := by
    have hpow_eq : t = s * H ^ ((j : ℝ) - β - 1 / 4) := by
      dsimp only [t, stageD]
      rw [← Real.rpow_natCast H j]
      have h1 : H ^ (j : ℝ) * (s * H ^ (-β)) * H ^ (-(1 : ℝ) / 4) =
          s * (H ^ (j : ℝ) * H ^ (-β) * H ^ (-(1 : ℝ) / 4)) := by ring
      rw [h1, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
      congr 2; ring
    have hexp : (j : ℝ) - β - 1 / 4 ≤ 3 := by
      have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
      linarith [hβ.1]
    have h1 : H ^ ((j : ℝ) - β - 1 / 4) ≤ H ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le hexp
    have h2 : s * H ^ ((j : ℝ) - β - 1 / 4) < H ^ (-(5 : ℝ)) * H ^ (3 : ℝ) :=
      calc s * H ^ ((j : ℝ) - β - 1 / 4)
          ≤ s * H ^ (3 : ℝ) := mul_le_mul_of_nonneg_left h1 hs0.le
        _ < H ^ (-(5 : ℝ)) * H ^ (3 : ℝ) := mul_lt_mul_of_pos_right hs_lt (by positivity)
    rw [hpow_eq]
    calc s * H ^ ((j : ℝ) - β - 1 / 4)
        < H ^ (-(5 : ℝ)) * H ^ (3 : ℝ) := h2
      _ = H ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hHpos]; norm_num
      _ ≤ H ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
  -- Find least `k : ℕ` with `H^(-1) * 2^(-k) ≤ t`.
  have hex : ∃ k : ℕ, H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) ≤ t := by
    have htend : Tendsto (fun k : ℕ => H ^ (-(1 : ℝ)) * ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (H ^ (-(1 : ℝ)))
    obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds ht_pos)).exists
    refine ⟨k, ?_⟩
    have heq : (2 : ℝ) ^ (-(k : ℤ)) = ((1 : ℝ) / 2) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact hk.le
  let k : ℕ := Nat.find hex
  have hk_le : H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) ≤ t := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq] at hk_le
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hk_le
    linarith
  have hk_prev : t < H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex (by omega : k - 1 < k) hle
  have hdouble : H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) =
      2 * (H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))) := by
    have hsub : (-((k - 1 : ℕ) : ℤ)) = -(k : ℤ) + 1 := by omega
    rw [hsub, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hdouble] at hk_prev
  exact ⟨k, by linarith, hk_le⟩

/-- Pointwise Eq. (11) `qStage` deficit bound. -/
lemma qStage_deficit_pointwise_le
    {H s β γ δ s' : ℝ} (hH : 100 ≤ H) (hδ0 : 0 < δ) (hγ : γ ∈ Ioo ((1 : ℝ) / 3) (1 / 2))
    (hs0 : 0 < s) (hs_lt : s < H ^ (-(5 : ℝ))) (hβ0 : 0 < β)
    {c : ℂ → Fin 3} (hc : Measurable c)
    {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hs'_pos : 0 < s') (hs'_le : s' ≤ stageD H s β j * H ^ (-(1 : ℝ) / 4))
    (col : Fin 3) (x : ℂ) :
    max 0 ((2 : ℝ) / 5 - qStage H s β γ δ c j col x) ≤
      (2 : ℝ) / 5 * diskAvg (H ^ (1 - γ))
          (fun z => if z ∈ badSet H δ c s' then (1 : ℝ) else 0) x +
        (4 * H ^ (-(2 : ℝ) / 5) + 4 * H ^ (-(1 : ℝ) / 2) + 4 * (H ^ (-(1 : ℝ) / 4) / δ)) := by
  have hHpos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hj0 : j ≠ 0 := by omega
  set R₀ : ℝ := H ^ ((1 : ℝ) / 10)
  set D : ℝ := H ^ (1 - γ)
  set d : ℝ := stageD H s β j
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hd_pos : 0 < d := stageD_pos hHpos hs0 j
  have hrad_eq : stageRad H γ j = D := by simp [stageRad, hj0, D]
  -- Step 1: Compare `diskAvg D (l_δ ∘ P_{s'})` with `diskAvg D (l_δ ∘ P_d) = qStage j col`.
  have hcomp1 := diskAvg_rampL_scale_comparison hs'_pos hd_pos hD_pos hδ0
    (colorInd_measurable hc col) (colorInd_mem_Icc c col) x
  -- Step 2: Compare `diskAvg D (P_{R₀} (l_δ ∘ P_{s'}))` with `diskAvg D (l_δ ∘ P_{s'})`.
  have hl_s'_m : Measurable (fun z => rampL δ (diskAvg s' (colorInd c col) z)) :=
    (measurable_rampL δ).comp (diskAvg_measurable (colorInd_measurable hc col))
  have hl_s'_bd : ∀ z, |rampL δ (diskAvg s' (colorInd c col) z)| ≤ 1 := fun z =>
    abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)
  have hcomp2 := diskAvg_comp_sub_le hR₀_pos hD_pos hl_s'_m hl_s'_bd x
  rw [mul_one] at hcomp2
  -- Step 3: Pointwise `(2/5) * (1 - 1_{B'}) ≤ P_{R₀}(l_δ ∘ P_{s'})`.
  let indB : ℂ → ℝ := fun z => if z ∈ badSet H δ c s' then 1 else 0
  have hindB_m : Measurable indB := Measurable.ite (measurableSet_badSet hc) measurable_const measurable_const
  have hindB_bd : ∀ z, |indB z| ≤ 1 := fun z => by dsimp only [indB]; split_ifs <;> norm_num
  have hpt_bad : ∀ z : ℂ, (2 : ℝ) / 5 * (1 - indB z) ≤
      diskAvg R₀ (fun w => rampL δ (diskAvg s' (colorInd c col) w)) z := by
    intro z
    dsimp only [indB]
    by_cases hz : z ∈ badSet H δ c s'
    · simp only [hz, ↓reduceIte, sub_self, mul_zero]
      exact diskAvg_nonneg hR₀_pos (fun w => (rampL_mem_Icc _ _).1) z
    · simp only [hz, ↓reduceIte, sub_zero, mul_one]
      have hnot : ¬ ∃ k : Fin 3, diskAvg R₀ (fun w => rampL δ (diskAvg s' (colorInd c k) w)) z ≤ 2 / 5 := hz
      push Not at hnot
      exact (hnot col).le
  have hmono_bad := diskAvg_mono hD_pos (M := 1)
    (f := fun z => (2 : ℝ) / 5 * (1 - indB z))
    (g := diskAvg R₀ (fun w => rampL δ (diskAvg s' (colorInd c col) w)))
    (measurable_const.mul (measurable_const.sub hindB_m))
    (diskAvg_measurable hl_s'_m)
    (fun z => by
      dsimp only [indB]
      split_ifs <;> norm_num)
    (fun z => abs_diskAvg_le hR₀_pos hl_s'_m hl_s'_bd z)
    hpt_bad x
  have hlhs_bad : diskAvg D (fun z => (2 : ℝ) / 5 * (1 - indB z)) x =
      (2 : ℝ) / 5 * (1 - diskAvg D indB x) := by
    rw [diskAvg_const_mul, diskAvg_sub (M := 1) measurable_const hindB_m
      (fun _ => by norm_num) hindB_bd x, diskAvg_const hD_pos 1 x]
  rw [hlhs_bad] at hmono_bad
  -- Step 4: Bound the three error ratios `R₀ / D`, `d / D`, `s' / (δ * d)`.
  have hR₀_D : R₀ / D ≤ H ^ (-(2 : ℝ) / 5) := by
    dsimp only [R₀, D]
    rw [← Real.rpow_sub hHpos]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [hγ.2])
  have hd_le_one : d ≤ 1 := by
    dsimp only [d, stageD]
    have hj_le : H ^ j ≤ H ^ (3 : ℕ) := pow_le_pow_right₀ hH1 hj3
    have hβ_le : H ^ (-β) ≤ 1 := by
      calc H ^ (-β) ≤ H ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
        _ = 1 := Real.rpow_zero H
    have hH3 : H ^ (3 : ℕ) * H ^ (-(5 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hHpos]
      calc H ^ ((3 : ℝ) + -5) ≤ H ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
        _ = 1 := Real.rpow_zero H
    have h1 : s * H ^ (-β) ≤ H ^ (-(5 : ℝ)) := by nlinarith [hs_lt, hβ_le]
    calc H ^ j * (s * H ^ (-β))
        ≤ H ^ (3 : ℕ) * H ^ (-(5 : ℝ)) :=
          mul_le_mul hj_le h1 (by positivity) (by positivity)
      _ ≤ 1 := hH3
  have hd_D : d / D ≤ H ^ (-(1 : ℝ) / 2) := by
    have hD_ge : H ^ ((1 : ℝ) / 2) ≤ D := by
      dsimp only [D]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [hγ.2])
    calc d / D ≤ 1 / D := div_le_div_of_nonneg_right hd_le_one hD_pos.le
      _ ≤ 1 / H ^ ((1 : ℝ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hD_ge
      _ = H ^ (-(1 : ℝ) / 2) := by rw [one_div, ← Real.rpow_neg hHpos.le]; ring_nf
  have hs'_d : s' / (δ * d) ≤ H ^ (-(1 : ℝ) / 4) / δ := by
    calc s' / (δ * d)
        ≤ (d * H ^ (-(1 : ℝ) / 4)) / (δ * d) :=
          div_le_div_of_nonneg_right hs'_le (by positivity)
      _ = H ^ (-(1 : ℝ) / 4) / δ := by field_simp [hδ0.ne', hd_pos.ne']
  -- Combine all inequalities.
  have hq_eq : qStage H s β γ δ c j col x =
      diskAvg D (fun z => rampL δ (diskAvg d (colorInd c col) z)) x := by
    unfold qStage pStage; rw [hrad_eq]
  rw [hq_eq]
  have h2_hi := (abs_le.mp hcomp2).2
  have hdiff : (2 : ℝ) / 5 - diskAvg D (fun z => rampL δ (diskAvg d (colorInd c col) z)) x ≤
      (2 : ℝ) / 5 * diskAvg D indB x +
        (4 * H ^ (-(2 : ℝ) / 5) + 4 * H ^ (-(1 : ℝ) / 2) + 4 * (H ^ (-(1 : ℝ) / 4) / δ)) := by
    linarith
  have hrhs_nn : 0 ≤ (2 : ℝ) / 5 * diskAvg D indB x +
      (4 * H ^ (-(2 : ℝ) / 5) + 4 * H ^ (-(1 : ℝ) / 2) + 4 * (H ^ (-(1 : ℝ) / 4) / δ)) := by
    have hnn : 0 ≤ diskAvg D indB x := diskAvg_nonneg hD_pos (fun z => by dsimp only [indB]; split_ifs <;> norm_num) x
    positivity
  exact max_le hrhs_nn hdiff

/-- Fixed-`η` extraction: from `S : PathStageSeq η` and any `ε > 0`, construct a finite-`H`
one-path probability law `(μ, M, Q, c0)` satisfying all 9 quantitative bounds within `ε`
(and `(2/5) * C_bad * η^(1/5) + ε` for the non-root `q`-deficit). -/
theorem exists_approx_path_law {η : ℝ} (S : PathStageSeq η) {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : ProbabilityMeasure PathSpace)
      (M : Fin 3 → Fin 3 → UnitI) (Q : Fin 4 → Fin 3 → UnitI) (c0 : Fin 3),
      (Q 0 c0 : ℝ) ≤ 2 / 5 + ε ∧
      (∀ (j col : Fin 3) (e : Fin 11),
        ∫ ω, Phi (obsH ω j col (spindleEdge e).1)
          (obsH ω j col (spindleEdge e).2) (obsQ ω j col e) ∂(μ : Measure PathSpace) ≤ ε) ∧
      (∀ (j col : Fin 3),
        ∫ ω, Phi (obsN ω j col) (obsM ω j col) (obsQ ω j col 0) ∂(μ : Measure PathSpace) ≤ ε) ∧
      (∀ (j col : Fin 3) (e : Fin 11),
        ∫ ω, max 0 ((2 : ℝ) / 5 - obsQ ω j col e) ∂(μ : Measure PathSpace) ≤
          (2 : ℝ) / 5 * C_bad * η ^ ((1 : ℝ) / 5) + ε) ∧
      (∀ (j col : Fin 3),
        ∫ ω, max 0 (obsN ω j col - obsH ω j col 0) ∂(μ : Measure PathSpace) = 0) ∧
      (∀ (j col : Fin 3) (i : Fin 7),
        |(∫ ω, obsH ω j col i ∂(μ : Measure PathSpace)) - (M j col : ℝ)| ≤ ε) ∧
      (∀ (j col : Fin 3),
        |(∫ ω, obsM ω j col ∂(μ : Measure PathSpace)) - (Q ⟨j.1, by omega⟩ col : ℝ)| ≤ ε) ∧
      (∀ (j col : Fin 3),
        (∫ ω, obsQ ω j col 0 ∂(μ : Measure PathSpace)) - (Q ⟨j.1 + 1, by omega⟩ col : ℝ) = 0) ∧
      (∀ (j col : Fin 3),
        max 0 (1 - ((Q ⟨j.1, by omega⟩ col : ℝ) +
          ∑ b ∈ Finset.univ.erase col, (M j b : ℝ))) = 0) ∧
      (∀ (j col : Fin 3),
        max 0 ((∫ ω, (obsH ω j col 0 - obsN ω j col) ∂(μ : Measure PathSpace)) -
          ((Q ⟨j.1, by omega⟩ 0 : ℝ) + (Q ⟨j.1, by omega⟩ 1 : ℝ) + (Q ⟨j.1, by omega⟩ 2 : ℝ) +
           2 * ((M j 0 : ℝ) + (M j 1 : ℝ) + (M j 2 : ℝ)) - 3)) ≤ ε) := by
  have hη0 : 0 < η := S.hη.1
  have hη1 : η ≤ 1 := by linarith [S.hη.2]
  have hδ0 : 0 < S.δ := S.hδ.1
  have hδ6 : 6 * S.δ < 1 := by linarith [S.hδ.2]
  have hδ1 : S.δ < 1 := by linarith [S.hδ.2]
  have hβ0 : 0 < S.β := by linarith [S.hβ.1]
  have hγ0 : 0 < S.γ := by linarith [S.hγ.1]
  -- Helper: negative powers of `S.H n` tend to `0`.
  have hrpow_zero : ∀ p : ℝ, p < 0 → Tendsto (fun n => (S.H n) ^ p) atTop (𝓝 0) :=
    fun p hp => (tendsto_rpow_neg_atTop (by linarith : 0 < -p)).comp S.hH_tendsto |>.congr (fun n => by
      simp [neg_neg])
  -- Collect all finitely many `∀ᶠ n` conditions so we can pick a single large `n`.
  have hev_root : ∀ᶠ n in atTop,
      4 * (S.H n) ^ (-(1 : ℝ)) + 4 * ((S.H n) ^ (-S.β) / S.δ) ≤ ε := by
    have ht : Tendsto (fun n => 4 * (S.H n) ^ (-(1 : ℝ)) + 4 * ((S.H n) ^ (-S.β) / S.δ))
        atTop (𝓝 0) := by
      have h1 := (hrpow_zero (-1) (by norm_num)).const_mul 4
      have h2 := ((hrpow_zero (-S.β) (by linarith)).div_const S.δ).const_mul 4
      simpa using h1.add h2
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn => hn.le
  have hev_qerr : ∀ᶠ n in atTop,
      4 * (S.H n) ^ (-(2 : ℝ) / 5) + 4 * (S.H n) ^ (-(1 : ℝ) / 2) +
        4 * ((S.H n) ^ (-(1 : ℝ) / 4) / S.δ) ≤ ε := by
    have ht : Tendsto (fun n => 4 * (S.H n) ^ (-(2 : ℝ) / 5) + 4 * (S.H n) ^ (-(1 : ℝ) / 2) +
        4 * ((S.H n) ^ (-(1 : ℝ) / 4) / S.δ)) atTop (𝓝 0) := by
      have h1 := (hrpow_zero (-(2 : ℝ) / 5) (by norm_num)).const_mul 4
      have h2 := (hrpow_zero (-(1 : ℝ) / 2) (by norm_num)).const_mul 4
      have h3 := ((hrpow_zero (-(1 : ℝ) / 4) (by norm_num)).div_const S.δ).const_mul 4
      simpa using (h1.add h2).add h3
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn => hn.le
  have hev_mean : ∀ᶠ n in atTop, 12 * (S.H n) ^ (-(1 : ℝ) / 10) ≤ ε := by
    have ht : Tendsto (fun n => 12 * (S.H n) ^ (-(1 : ℝ) / 10)) atTop (𝓝 0) := by
      simpa using (hrpow_zero (-(1 : ℝ) / 10) (by norm_num)).const_mul 12
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn => hn.le
  have hev_ggl : ∀ᶠ n in atTop, ∀ (j col : Fin 3),
      (300 / η) * ((1 / (Real.pi * (10 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (10 * S.H n),
            Phi
              (hWeight (S.H n) (S.s n) S.β S.γ S.δ (S.c n) j.1 col z)
              (hWeight (S.H n) (S.s n) S.β S.γ S.δ (S.c n) j.1 col
                (z + Complex.exp (Complex.I * (θ : ℂ))))
              (qStage (S.H n) (S.s n) S.β S.γ S.δ (S.c n) (j.1 + 1) col
                (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤ ε := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro col
    have ht := (S.heq12_ggl j col).const_mul (300 / η)
    rw [mul_zero] at ht
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn => hn.le
  have hev_ell : ∀ᶠ n in atTop, ∀ (j col : Fin 3),
      (300 / η) * ((1 / (Real.pi * (10 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (10 * S.H n),
            Phi
              (nWeight (S.H n) (S.s n) S.β S.γ S.δ (S.c n) j.1 col z)
              (mWeight (S.H n) (S.s n) S.β S.γ S.δ (S.c n) j.1 col
                (z + Complex.exp (Complex.I * (θ : ℂ))))
              (qStage (S.H n) (S.s n) S.β S.γ S.δ (S.c n) (j.1 + 1) col
                (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤ ε := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro col
    have ht := (S.heq12_ell j col).const_mul (300 / η)
    rw [mul_zero] at ht
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn => hn.le
  -- Pick a single `n` satisfying all 5 asymptotic conditions.
  obtain ⟨n, hn_root, hn_qerr, hn_mean, hn_ggl, hn_ell⟩ :=
    (hev_root.and (hev_qerr.and (hev_mean.and (hev_ggl.and hev_ell)))).exists
  set H : ℝ := S.H n
  set s : ℝ := S.s n
  set c : ℂ → Fin 3 := S.c n
  have hH100 : 100 ≤ H := S.hH_ge n
  have hHpos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hc_meas : Measurable c := S.hc_meas n
  have hs0 : 0 < s := S.hs_pos n
  have hs_lt : s < H ^ (-(5 : ℝ)) := S.hs_lt n
  -- Select root colour `c0` and exact-measure root set `R_set`.
  obtain ⟨c0, R_set, hRm, hRsub_both, hRvol⟩ :=
    exists_root_set hHpos hη0 hc_meas (S.hroot_bad n)
  have hRsub_col : R_set ⊆ badSetCol H S.δ c s c0 := hRsub_both.trans inter_subset_left
  have hRsub_ball : R_set ⊆ Metric.ball (0 : ℂ) H := hRsub_both.trans inter_subset_right
  have hRtop : MeasureTheory.volume R_set ≠ ∞ := ((measure_mono hRsub_ball).trans_lt measure_ball_lt_top).ne
  have hR0 : MeasureTheory.volume R_set ≠ 0 := by
    intro h
    have h1 : MeasureTheory.volume.real R_set = 0 := by simp [Measure.real_def, h]
    rw [hRvol] at h1
    have hpos : 0 < (η / 3) * (Real.pi * H ^ 2) := by positivity
    linarith
  set D₀ : ℝ := stageRad H S.γ 0
  set D₁ : ℝ := stageRad H S.γ 1
  set D₂ : ℝ := stageRad H S.γ 2
  set a : ℝ := stageA H S.γ
  have hD₀_pos : 0 < D₀ := stageRad_pos hHpos 0
  have hD₁_pos : 0 < D₁ := stageRad_pos hHpos 1
  have hD₂_pos : 0 < D₂ := stageRad_pos hHpos 2
  have ha_pos : 0 < a := stageA_pos hHpos
  have hD₀_le : D₀ ≤ H := stageRad_le_H hH1 hγ0.le 0
  have hD₁_le : D₁ ≤ H := stageRad_le_H hH1 hγ0.le 1
  have hD₂_le : D₂ ≤ H := stageRad_le_H hH1 hγ0.le 2
  -- Construct `P`, `μ`, `M`, `Q`.
  let P : Measure PathOmega := pathMeasure R_set D₀ D₁ D₂
  have : IsProbabilityMeasure (unifC R_set) := isProbabilityMeasure_unifC hR0 hRtop
  have : IsProbabilityMeasure P := isProbabilityMeasure_pathMeasure hR0 hRtop hD₀_pos hD₁_pos hD₂_pos
  let obs : PathOmega → PathSpace := obsMap H s S.β S.γ S.δ hHpos c hc_meas
  have hobs_meas : Measurable obs := measurable_obsMap H s S.β S.γ S.δ hHpos c hc_meas
  have : IsProbabilityMeasure (P.map obs) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hobs_meas.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let μ : ProbabilityMeasure PathSpace := ⟨P.map obs, inferInstance⟩
  let M : Fin 3 → Fin 3 → UnitI := fun j col =>
    ⟨∫ ω, mStage H s S.β S.γ S.δ c j.1 col (nodePos H ω ⟨j.1, by omega⟩) ∂P,
     ⟨integral_nonneg fun ω => (mStage_mem_Icc hHpos hc_meas j.1 col _).1,
      (integral_mono
        (integrable_of_bounded_prob P
          ((mStage_measurable hc_meas j.1 col).comp (measurable_nodePos H ⟨j.1, by omega⟩))
          (fun ω => abs_le_one_of_mem_Icc (mStage_mem_Icc hHpos hc_meas j.1 col _)))
        (integrable_const 1)
        (fun ω => (mStage_mem_Icc hHpos hc_meas j.1 col _).2)).trans_eq (by simp)⟩⟩
  let Q : Fin 4 → Fin 3 → UnitI := fun j col =>
    ⟨∫ ω, qStage H s S.β S.γ S.δ c j.1 col (nodePos H ω j) ∂P,
     ⟨integral_nonneg fun ω => (qStage_mem_Icc hHpos hc_meas j.1 col _).1,
      (integral_mono
        (integrable_of_bounded_prob P
          ((qStage_measurable hc_meas j.1 col).comp (measurable_nodePos H j))
          (fun ω => abs_le_one_of_mem_Icc (qStage_mem_Icc hHpos hc_meas j.1 col _)))
        (integrable_const 1)
        (fun ω => (qStage_mem_Icc hHpos hc_meas j.1 col _).2)).trans_eq (by simp)⟩⟩
  -- Pullback integral helper along `obs`.
  have hmap_int : ∀ (F : PathSpace → ℝ), Continuous F →
      ∫ ω, F ω ∂(μ : Measure PathSpace) = ∫ x, F (obs x) ∂P := fun F hF =>
    MeasureTheory.integral_map hobs_meas.aemeasurable hF.aestronglyMeasurable
  -- Common bound on `4 * (a + 2) / stageRad H S.γ j.1`:
  have hmean_err : ∀ j : Fin 3,
      4 * (1 : ℝ) * (a + 2) / (match j with | 0 => D₀ | 1 => D₁ | 2 => D₂) ≤ ε := by
    intro j
    set Dj : ℝ := match j with | 0 => D₀ | 1 => D₁ | 2 => D₂
    have ha1 : a ≤ 1 := stageA_le_one hH1 hγ0.le
    have hDj_pos : 0 < Dj := by dsimp only [Dj]; fin_cases j <;> positivity
    have hDj_ge : H ^ ((1 : ℝ) / 10) ≤ Dj := by
      dsimp only [Dj]
      fin_cases j
      · exact stageRad_ge_R hH1 S.hγ.2.le 0
      · exact stageRad_ge_R hH1 S.hγ.2.le 1
      · exact stageRad_ge_R hH1 S.hγ.2.le 2
    have h1 : 4 * (1 : ℝ) * (a + 2) / Dj ≤ 12 / H ^ ((1 : ℝ) / 10) := by
      calc 4 * (1 : ℝ) * (a + 2) / Dj
          ≤ 12 / Dj := div_le_div_of_nonneg_right (by linarith) hDj_pos.le
        _ ≤ 12 / H ^ ((1 : ℝ) / 10) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hDj_ge
    have h2 : 12 / H ^ ((1 : ℝ) / 10) = 12 * H ^ (-(1 : ℝ) / 10) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hHpos.le]; ring_nf
    linarith
  have hrad_all : ∀ j : Fin 3,
      (match j with | 0 => D₀ | 1 => D₁ | 2 => D₂) = stageRad H S.γ j.1 := by
    intro j; fin_cases j <;> rfl
  refine ⟨μ, M, Q, c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Root badness: `(Q 0 c0 : ℝ) ≤ 2 / 5 + ε`.
    change ∫ ω, qStage H s S.β S.γ S.δ c 0 c0 ω.1 ∂P ≤ 2 / 5 + ε
    rw [integral_pathMeasure_root hR0 hRtop hD₀_pos hD₁_pos hD₂_pos
      (qStage_measurable hc_meas 0 c0)
      (fun z => abs_le_one_of_mem_Icc (qStage_mem_Icc hHpos hc_meas 0 c0 z))]
    have hpt : ∀ x ∈ R_set, qStage H s S.β S.γ S.δ c 0 c0 x ≤ 2 / 5 + ε := by
      intro x hx
      have hbadx : diskAvg (H ^ ((1 : ℝ) / 10))
          (fun z => rampL S.δ (diskAvg s (colorInd c c0) z)) x ≤ 2 / 5 := hRsub_col hx
      have hcomp := diskAvg_rampL_scale_comparison (stageD_pos (β := S.β) hHpos hs0 0) hs0
        (by positivity : 0 < H ^ ((1 : ℝ) / 10)) hδ0
        (colorInd_measurable hc_meas c0) (colorInd_mem_Icc c c0) x
      have hs_R : s / H ^ ((1 : ℝ) / 10) ≤ H ^ (-(1 : ℝ)) := by
        have hR1 : 1 ≤ H ^ ((1 : ℝ) / 10) := Real.one_le_rpow hH1 (by norm_num)
        have hs1 : s ≤ H ^ (-(1 : ℝ)) :=
          hs_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num))
        calc s / H ^ ((1 : ℝ) / 10) ≤ s / 1 :=
              div_le_div_of_nonneg_left hs0.le zero_lt_one hR1
          _ = s := div_one s
          _ ≤ H ^ (-(1 : ℝ)) := hs1
      have hd0_s : stageD H s S.β 0 / (S.δ * s) = H ^ (-S.β) / S.δ := by
        unfold stageD; rw [pow_zero, one_mul]; field_simp [hs0.ne', hδ0.ne']
      have hq0_eq : qStage H s S.β S.γ S.δ c 0 c0 x =
          diskAvg (H ^ ((1 : ℝ) / 10)) (fun z => rampL S.δ (diskAvg (stageD H s S.β 0) (colorInd c c0) z)) x := by
        simp [qStage, pStage, stageRad]
      rw [hq0_eq]
      rw [hd0_s] at hcomp
      linarith
    have hint : Integrable (qStage H s S.β S.γ S.δ c 0 c0) (unifC R_set) :=
      integrable_of_bounded_prob _ (qStage_measurable hc_meas 0 c0)
        (fun z => abs_le_one_of_mem_Icc (qStage_mem_Icc hHpos hc_meas 0 c0 z))
    calc ∫ x, qStage H s S.β S.γ S.δ c 0 c0 x ∂(unifC R_set)
        ≤ ∫ _ : ℂ, (2 / 5 + ε) ∂(unifC R_set) :=
          integral_mono_ae hint (integrable_const _)
            ((ae_mem_unifC hRm).mono fun x hx => hpt x hx)
      _ = 2 / 5 + ε := by simp
  · -- (2) `edge_hh`: `∫ Phi(obsH e.1, obsH e.2, obsQ e) dμ ≤ ε`.
    intro j col e
    have hcont : Continuous (fun ω : PathSpace =>
        Phi (obsH ω j col (spindleEdge e).1) (obsH ω j col (spindleEdge e).2) (obsQ ω j col e)) :=
      Phi_continuous.comp ((continuous_obsH j col _).prodMk
        ((continuous_obsH j col _).prodMk (continuous_obsQ j col e)))
    rw [hmap_int _ hcont]
    exact (integral_pathMeasure_edge_Phi_le hH100 hη0 hD₀_pos hD₁_pos hD₂_pos
      hD₀_le hD₁_le hD₂_le hRm hRsub_ball hRvol
      (hWeight_measurable hc_meas j.1 col) (hWeight_measurable hc_meas j.1 col)
      (qStage_measurable hc_meas (j.1 + 1) col)
      (hWeight_mem_Icc hHpos hc_meas j.1 col) (hWeight_mem_Icc hHpos hc_meas j.1 col)
      (qStage_mem_Icc hHpos hc_meas (j.1 + 1) col) j e).trans (hn_ggl j col)
  · -- (3) `edge_nm`: `∫ Phi(obsN, obsM, obsQ 0) dμ ≤ ε`.
    intro j col
    have hcont : Continuous (fun ω : PathSpace =>
        Phi (obsN ω j col) (obsM ω j col) (obsQ ω j col 0)) :=
      Phi_continuous.comp ((continuous_obsN j col).prodMk
        ((continuous_obsM j col).prodMk (continuous_obsQ j col 0)))
    rw [hmap_int _ hcont]
    exact (integral_pathMeasure_edge_Phi_le hH100 hη0 hD₀_pos hD₁_pos hD₂_pos
      hD₀_le hD₁_le hD₂_le hRm hRsub_ball hRvol
      (nWeight_measurable hc_meas j.1 col) (mWeight_measurable hc_meas j.1 col)
      (qStage_measurable hc_meas (j.1 + 1) col)
      (nWeight_mem_Icc hHpos hc_meas j.1 col) (mWeight_mem_Icc hHpos hc_meas j.1 col)
      (qStage_mem_Icc hHpos hc_meas (j.1 + 1) col) j 0).trans (hn_ell j col)
  · -- (4) `q_deficit`: `∫ max 0 (2/5 - obsQ j col e) dμ ≤ (2/5) * C_bad * η^(1/5) + ε`.
    intro j col e
    have hcont : Continuous (fun ω : PathSpace => max 0 ((2 : ℝ) / 5 - obsQ ω j col e)) :=
      continuous_const.max (continuous_const.sub (continuous_obsQ j col e))
    rw [hmap_int _ hcont]
    obtain ⟨k, hk_gt, hk_le⟩ :=
      exists_earlier_dyadic_scale hH100 S.hβ hs0 hs_lt (j := j.1 + 1) (by omega) (by omega)
    set s' : ℝ := H ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))
    have hs'_pos : 0 < s' := lt_trans hs0 hk_gt
    have hB_sparse : ∀ x₀ : ℂ, MeasureTheory.volume.real (badSet H S.δ c s' ∩ Metric.ball x₀ H) ≤
        η * (Real.pi * H ^ 2) := S.hearlier_sparse n k hk_gt
    have hD_pos : 0 < H ^ (1 - S.γ) := by positivity
    have hD_le : H ^ (1 - S.γ) ≤ H := by
      calc H ^ (1 - S.γ) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
        _ = H := Real.rpow_one H
    let indB : ℂ → ℝ := fun z => if z ∈ badSet H S.δ c s' then 1 else 0
    have hindB_m : Measurable indB :=
      Measurable.ite (measurableSet_badSet hc_meas) measurable_const measurable_const
    have hindB_mem : ∀ z, indB z ∈ Icc (0 : ℝ) 1 := fun z => by dsimp only [indB]; split_ifs <;> norm_num
    have hpt : ∀ ω : PathOmega,
        max 0 ((2 : ℝ) / 5 - qStage H s S.β S.γ S.δ c (j.1 + 1) col (childPos H ω j e)) ≤
          (2 : ℝ) / 5 * diskAvg (H ^ (1 - S.γ)) indB (childPos H ω j e) + ε := fun ω =>
      (qStage_deficit_pointwise_le hH100 hδ0 S.hγ hs0 hs_lt hβ0 hc_meas
        (by omega) (by omega) hs'_pos hk_le col (childPos H ω j e)).trans (by linarith [hn_qerr])
    have hlhs_int : Integrable (fun ω =>
        max 0 ((2 : ℝ) / 5 - qStage H s S.β S.γ S.δ c (j.1 + 1) col (childPos H ω j e))) P :=
      integrable_of_bounded_prob P (C := 1)
        (measurable_const.max (measurable_const.sub
          ((qStage_measurable hc_meas (j.1 + 1) col).comp (measurable_childPos H j e))))
        (fun ω => by
          rw [abs_of_nonneg (le_max_left _ _)]
          have hqnn : 0 ≤ qStage H s S.β S.γ S.δ c (j.1 + 1) col (childPos H ω j e) :=
            (qStage_mem_Icc hHpos hc_meas (j.1 + 1) col _).1
          exact max_le (by norm_num) (by linarith))
    have havg_int : Integrable (fun ω => diskAvg (H ^ (1 - S.γ)) indB (childPos H ω j e)) P :=
      integrable_of_bounded_prob P
        ((diskAvg_measurable hindB_m).comp (measurable_childPos H j e))
        (fun ω => abs_le_one_of_mem_Icc (diskAvg_mem_Icc hD_pos hindB_m hindB_mem _))
    have hhit := integral_pathMeasure_bad_hit_le hH100 hη0 hη1
      hD₀_pos hD₁_pos hD₂_pos hD_pos hD₀_le hD₁_le hD₂_le hD_le
      hRm hRsub_ball hRvol (measurableSet_badSet hc_meas) hB_sparse j e
    calc ∫ ω, max 0 ((2 : ℝ) / 5 - qStage H s S.β S.γ S.δ c (j.1 + 1) col (childPos H ω j e)) ∂P
        ≤ ∫ ω, ((2 : ℝ) / 5 * diskAvg (H ^ (1 - S.γ)) indB (childPos H ω j e) + ε) ∂P :=
          integral_mono hlhs_int ((havg_int.const_mul _).add (integrable_const _)) hpt
      _ = (2 : ℝ) / 5 * (∫ ω, diskAvg (H ^ (1 - S.γ)) indB (childPos H ω j e) ∂P) + ε := by
          rw [integral_add (havg_int.const_mul _) (integrable_const _), integral_const_mul]
          simp
      _ ≤ (2 : ℝ) / 5 * (C_bad * η ^ ((1 : ℝ) / 5)) + ε := by linarith
      _ = (2 : ℝ) / 5 * C_bad * η ^ ((1 : ℝ) / 5) + ε := by ring
  · -- (5) `n_excess`: exact `0`.
    intro j col
    have hcont : Continuous (fun ω : PathSpace => max 0 (obsN ω j col - obsH ω j col 0)) :=
      continuous_const.max ((continuous_obsN j col).sub (continuous_obsH j col 0))
    rw [hmap_int _ hcont]
    have hzero : (fun x : PathOmega => max 0 (obsN (obs x) j col - obsH (obs x) j col 0)) =
        fun _ => (0 : ℝ) := by
      ext x
      exact max_eq_left (sub_nonpos.mpr (nWeight_le_hWeight hHpos hδ0 hδ1 hc_meas j.1 col _))
    rw [hzero, integral_zero]
  · -- (6a) `mean_h`: `|E[obsH j col i] - M j col| ≤ ε`.
    intro j col i
    rw [hmap_int _ (continuous_obsH j col i)]
    have hbd := integral_pathMeasure_vertex_sub_node_le (H := H) (M := 1) ha_pos
      hD₀_pos hD₁_pos hD₂_pos hR0 hRtop
      (f := fun z => rampG S.δ (pStage H s S.β c j.1 col z))
      ((measurable_rampG S.δ).comp (pStage_measurable (H := H) (s := s) (β := S.β) hc_meas j.1 col))
      (fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _)) j i
    refine le_trans ?_ (hmean_err j)
    simpa only [obs, obsMap, obsH, hWeight, M, mStage, hrad_all j] using hbd
  · -- (6b) `mean_m`: `|E[obsM j col] - Q j col| ≤ ε`.
    intro j col
    rw [hmap_int _ (continuous_obsM j col)]
    have hbd := integral_pathMeasure_vertex_sub_node_le (H := H) (M := 1) ha_pos
      hD₀_pos hD₁_pos hD₂_pos hR0 hRtop
      (f := fun z => rampL S.δ (pStage H s S.β c j.1 col z))
      ((measurable_rampL S.δ).comp (pStage_measurable (H := H) (s := s) (β := S.β) hc_meas j.1 col))
      (fun z => abs_le_one_of_mem_Icc (rampL_mem_Icc _ _)) j 1
    refine le_trans ?_ (hmean_err j)
    simpa only [obs, obsMap, obsM, mWeight, Q, qStage, hrad_all j] using hbd
  · -- (7) `mean_q`: exact `0` by `childPos_zero_eq_nodePos`.
    intro j col
    rw [hmap_int _ (continuous_obsQ j col 0)]
    have heq : (fun ω : PathOmega => obsQ (obs ω) j col 0) =
        fun ω => qStage H s S.β S.γ S.δ c (j.1 + 1) col (nodePos H ω ⟨j.1 + 1, by omega⟩) := by
      ext ω
      simp only [obs, obsMap, obsQ, childPos_zero_eq_nodePos]
    rw [heq]
    exact sub_self _
  · -- (8) `slack`: exact `0` via `qStage_slack_pointwise`.
    intro j col
    apply max_eq_left
    have hq_int : Integrable (fun ω => qStage H s S.β S.γ S.δ c j.1 col (nodePos H ω ⟨j.1, by omega⟩)) P :=
      integrable_of_bounded_prob P
        ((qStage_measurable hc_meas j.1 col).comp (measurable_nodePos H ⟨j.1, by omega⟩))
        (fun ω => abs_le_one_of_mem_Icc (qStage_mem_Icc hHpos hc_meas j.1 col _))
    have hm_int : ∀ b : Fin 3,
        Integrable (fun ω => mStage H s S.β S.γ S.δ c j.1 b (nodePos H ω ⟨j.1, by omega⟩)) P := fun b =>
      integrable_of_bounded_prob P
        ((mStage_measurable hc_meas j.1 b).comp (measurable_nodePos H ⟨j.1, by omega⟩))
        (fun ω => abs_le_one_of_mem_Icc (mStage_mem_Icc hHpos hc_meas j.1 b _))
    have hms_int : Integrable
        (fun ω => ∑ b ∈ Finset.univ.erase col, mStage H s S.β S.γ S.δ c j.1 b (nodePos H ω ⟨j.1, by omega⟩)) P :=
      integrable_finsetSum _ fun b _ => hm_int b
    have hsum_int : Integrable
        (fun ω => qStage H s S.β S.γ S.δ c j.1 col (nodePos H ω ⟨j.1, by omega⟩) +
          ∑ b ∈ Finset.univ.erase col, mStage H s S.β S.γ S.δ c j.1 b (nodePos H ω ⟨j.1, by omega⟩)) P :=
      hq_int.add hms_int
    have h1 : (1 : ℝ) ≤ (Q ⟨j.1, by omega⟩ col : ℝ) +
        ∑ b ∈ Finset.univ.erase col, (M j b : ℝ) := by
      calc (1 : ℝ) = ∫ _ : PathOmega, (1 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, (qStage H s S.β S.γ S.δ c j.1 col (nodePos H ω ⟨j.1, by omega⟩) +
              ∑ b ∈ Finset.univ.erase col,
                mStage H s S.β S.γ S.δ c j.1 b (nodePos H ω ⟨j.1, by omega⟩)) ∂P :=
            integral_mono (integrable_const 1) hsum_int
              (fun ω => qStage_slack_pointwise hHpos hs0 hδ0 hc_meas j.1 col _)
        _ = (Q ⟨j.1, by omega⟩ col : ℝ) + ∑ b ∈ Finset.univ.erase col, (M j b : ℝ) := by
            rw [integral_add hq_int hms_int, integral_finsetSum _ fun b _ => hm_int b]
    linarith
  · -- (9) `gap`: `≤ ε` via `ramp_gap_total_pointwise` + `integral_pathMeasure_vertex_sub_node_le`.
    intro j col
    rw [hmap_int (fun ω => obsH ω j col 0 - obsN ω j col)
      ((continuous_obsH j col 0).sub (continuous_obsN j col))]
    let fGap : ℂ → ℝ := fun z =>
      rampG S.δ (pStage H s S.β c j.1 col z) - rampE S.δ (pStage H s S.β c j.1 col z)
    have hfGap_m : Measurable fGap :=
      ((measurable_rampG S.δ).comp (pStage_measurable hc_meas j.1 col)).sub
        ((measurable_rampE S.δ).comp (pStage_measurable hc_meas j.1 col))
    have hfGap_bd : ∀ z, |fGap z| ≤ 1 := fun z => by
      dsimp only [fGap]
      have hle := rampE_le_rampG hδ0 hδ1 (pStage H s S.β c j.1 col z)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [(rampG_mem_Icc S.δ (pStage H s S.β c j.1 col z)).2,
        (rampE_mem_Icc S.δ (pStage H s S.β c j.1 col z)).1]
    have hdiff_eq : (fun ω : PathOmega => obsH (obs ω) j col 0 - obsN (obs ω) j col) =
        fun ω => diskAvg a fGap (vertexPos H ω j 0) := by
      ext ω
      dsimp only [obs, obsMap, obsH, obsN, hWeight, nWeight, fGap]
      exact (diskAvg_sub (M := 1)
        ((measurable_rampG S.δ).comp (pStage_measurable hc_meas j.1 col))
        ((measurable_rampE S.δ).comp (pStage_measurable hc_meas j.1 col))
        (fun z => abs_le_one_of_mem_Icc (rampG_mem_Icc _ _))
        (fun z => abs_le_one_of_mem_Icc (rampE_mem_Icc _ _)) _).symm
    rw [hdiff_eq]
    have hbd_smooth := (integral_pathMeasure_vertex_sub_node_le (H := H) (M := 1) ha_pos
      hD₀_pos hD₁_pos hD₂_pos hR0 hRtop hfGap_m hfGap_bd j 0).trans (hmean_err j)
    rw [hrad_all j] at hbd_smooth
    have hbd_upper : ∫ ω, diskAvg a fGap (vertexPos H ω j 0) ∂P ≤
        (∫ ω, diskAvg (stageRad H S.γ j.1) fGap (nodePos H ω ⟨j.1, by omega⟩) ∂P) + ε := by
      linarith [(abs_le.mp hbd_smooth).2]
    have hq_i : ∀ k : Fin 3, Integrable
        (fun ω => qStage H s S.β S.γ S.δ c j.1 k (nodePos H ω ⟨j.1, by omega⟩)) P := fun k =>
      integrable_of_bounded_prob P
        ((qStage_measurable hc_meas j.1 k).comp (measurable_nodePos H ⟨j.1, by omega⟩))
        (fun ω => abs_le_one_of_mem_Icc (qStage_mem_Icc hHpos hc_meas j.1 k _))
    have hm_i : ∀ k : Fin 3, Integrable
        (fun ω => mStage H s S.β S.γ S.δ c j.1 k (nodePos H ω ⟨j.1, by omega⟩)) P := fun k =>
      integrable_of_bounded_prob P
        ((mStage_measurable hc_meas j.1 k).comp (measurable_nodePos H ⟨j.1, by omega⟩))
        (fun ω => abs_le_one_of_mem_Icc (mStage_mem_Icc hHpos hc_meas j.1 k _))
    have hgap_int : Integrable (fun ω => diskAvg (stageRad H S.γ j.1) fGap (nodePos H ω ⟨j.1, by omega⟩)) P :=
      integrable_of_bounded_prob P
        ((diskAvg_measurable hfGap_m).comp (measurable_nodePos H ⟨j.1, by omega⟩))
        (fun ω => abs_diskAvg_le (stageRad_pos hHpos j.1) hfGap_m hfGap_bd _)
    have hrhs_int : Integrable (fun ω =>
        qStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
        qStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
        qStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩) +
        2 * (mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
             mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
             mStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩)) - 3) P :=
      ((((hq_i 0).add (hq_i 1)).add (hq_i 2)).add
        ((((hm_i 0).add (hm_i 1)).add (hm_i 2)).const_mul 2)).sub (integrable_const 3)
    have hbd_pt : ∫ ω, diskAvg (stageRad H S.γ j.1) fGap (nodePos H ω ⟨j.1, by omega⟩) ∂P ≤
        (Q ⟨j.1, by omega⟩ 0 : ℝ) + (Q ⟨j.1, by omega⟩ 1 : ℝ) + (Q ⟨j.1, by omega⟩ 2 : ℝ) +
        2 * ((M j 0 : ℝ) + (M j 1 : ℝ) + (M j 2 : ℝ)) - 3 := by
      calc ∫ ω, diskAvg (stageRad H S.γ j.1) fGap (nodePos H ω ⟨j.1, by omega⟩) ∂P
          ≤ ∫ ω, (qStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
              qStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
              qStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩) +
              2 * (mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                   mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                   mStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩)) - 3) ∂P :=
            integral_mono hgap_int hrhs_int
              (fun ω => ramp_gap_total_pointwise hHpos hs0 hδ0 hδ6 hc_meas j.1 col _)
        _ = (Q ⟨j.1, by omega⟩ 0 : ℝ) + (Q ⟨j.1, by omega⟩ 1 : ℝ) + (Q ⟨j.1, by omega⟩ 2 : ℝ) +
            2 * ((M j 0 : ℝ) + (M j 1 : ℝ) + (M j 2 : ℝ)) - 3 := by
            have hq01 : Integrable (fun ω =>
                qStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                qStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩)) P :=
              (hq_i 0).add (hq_i 1)
            have hq012 : Integrable (fun ω =>
                qStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                qStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                qStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩)) P :=
              hq01.add (hq_i 2)
            have hm01 : Integrable (fun ω =>
                mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩)) P :=
              (hm_i 0).add (hm_i 1)
            have hm012 : Integrable (fun ω =>
                mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                mStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩)) P :=
              hm01.add (hm_i 2)
            have h2m : Integrable (fun ω =>
                2 * (mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                     mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                     mStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩))) P :=
              hm012.const_mul 2
            have hqm : Integrable (fun ω =>
                qStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                qStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                qStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩) +
                2 * (mStage H s S.β S.γ S.δ c j.1 0 (nodePos H ω ⟨j.1, by omega⟩) +
                     mStage H s S.β S.γ S.δ c j.1 1 (nodePos H ω ⟨j.1, by omega⟩) +
                     mStage H s S.β S.γ S.δ c j.1 2 (nodePos H ω ⟨j.1, by omega⟩))) P :=
              hq012.add h2m
            rw [integral_sub hqm (integrable_const 3), integral_add hq012 h2m,
              integral_const_mul, integral_add hq01 (hq_i 2), integral_add (hq_i 0) (hq_i 1),
              integral_add hm01 (hm_i 2), integral_add (hm_i 0) (hm_i 1)]
            simp [Q, M]
    exact max_le hε.le (by linarith)

/-! ### 5. Diagonal `ApproxPathSeq` extraction and main contradiction -/

/-- Infinite pigeonhole on `Fin 3`: every sequence `f : ℕ → Fin 3` has a strictly increasing
subsequence with constant value. -/
lemma exists_const_subseq_fin3 (f : ℕ → Fin 3) :
    ∃ (c0 : Fin 3) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = c0 := by
  have hex : ∃ c0 : Fin 3, Set.Infinite {m : ℕ | f m = c0} := by
    by_contra hno
    push Not at hno
    have hfin : (Set.univ : Set ℕ).Finite := by
      have hunion : (Set.univ : Set ℕ) = ⋃ c0 : Fin 3, {m : ℕ | f m = c0} := by
        ext m; simp
      rw [hunion]
      exact Set.finite_iUnion fun c0 => hno c0
    exact Set.infinite_univ hfin
  obtain ⟨c0, hinf⟩ := hex
  have hrec : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ f m = c0 := fun n =>
    let ⟨b, hb, hgt⟩ := hinf.exists_gt n
    ⟨b, hgt, hb⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hrec 0)) (fun _ prev => Classical.choose (hrec prev))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hrec (φ k))).1
  have hval : ∀ k : ℕ, f (φ k) = c0 := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hrec 0)).2
    | succ k => exact (Classical.choose_spec (hrec (φ k))).2
  exact ⟨c0, φ, hmono, hval⟩

/-- Main contradiction: no family of three-stage sequences
`PathStageSeq (1 / (10 * (m + 1)))` can exist across all `m : ℕ`. -/
theorem contradiction_of_stage_seq_family
    (hfam : ∀ m : ℕ, PathStageSeq (1 / (10 * ((m : ℝ) + 1)))) : False := by
  -- Extract a finite-`H` approximate path law for each `m : ℕ` with error `1 / (m + 1)`.
  have hex : ∀ m : ℕ,
      ∃ (μ : ProbabilityMeasure PathSpace)
        (M : Fin 3 → Fin 3 → UnitI) (Q : Fin 4 → Fin 3 → UnitI) (c0 : Fin 3),
        (Q 0 c0 : ℝ) ≤ 2 / 5 + 1 / ((m : ℝ) + 1) ∧
        (∀ (j col : Fin 3) (e : Fin 11),
          ∫ ω, Phi (obsH ω j col (spindleEdge e).1)
            (obsH ω j col (spindleEdge e).2) (obsQ ω j col e) ∂(μ : Measure PathSpace) ≤
            1 / ((m : ℝ) + 1)) ∧
        (∀ (j col : Fin 3),
          ∫ ω, Phi (obsN ω j col) (obsM ω j col) (obsQ ω j col 0) ∂(μ : Measure PathSpace) ≤
            1 / ((m : ℝ) + 1)) ∧
        (∀ (j col : Fin 3) (e : Fin 11),
          ∫ ω, max 0 ((2 : ℝ) / 5 - obsQ ω j col e) ∂(μ : Measure PathSpace) ≤
            (2 : ℝ) / 5 * C_bad * (1 / (10 * ((m : ℝ) + 1))) ^ ((1 : ℝ) / 5) +
              1 / ((m : ℝ) + 1)) ∧
        (∀ (j col : Fin 3),
          ∫ ω, max 0 (obsN ω j col - obsH ω j col 0) ∂(μ : Measure PathSpace) = 0) ∧
        (∀ (j col : Fin 3) (i : Fin 7),
          |(∫ ω, obsH ω j col i ∂(μ : Measure PathSpace)) - (M j col : ℝ)| ≤
            1 / ((m : ℝ) + 1)) ∧
        (∀ (j col : Fin 3),
          |(∫ ω, obsM ω j col ∂(μ : Measure PathSpace)) - (Q ⟨j.1, by omega⟩ col : ℝ)| ≤
            1 / ((m : ℝ) + 1)) ∧
        (∀ (j col : Fin 3),
          (∫ ω, obsQ ω j col 0 ∂(μ : Measure PathSpace)) - (Q ⟨j.1 + 1, by omega⟩ col : ℝ) = 0) ∧
        (∀ (j col : Fin 3),
          max 0 (1 - ((Q ⟨j.1, by omega⟩ col : ℝ) +
            ∑ b ∈ Finset.univ.erase col, (M j b : ℝ))) = 0) ∧
        (∀ (j col : Fin 3),
          max 0 ((∫ ω, (obsH ω j col 0 - obsN ω j col) ∂(μ : Measure PathSpace)) -
            ((Q ⟨j.1, by omega⟩ 0 : ℝ) + (Q ⟨j.1, by omega⟩ 1 : ℝ) + (Q ⟨j.1, by omega⟩ 2 : ℝ) +
             2 * ((M j 0 : ℝ) + (M j 1 : ℝ) + (M j 2 : ℝ)) - 3)) ≤ 1 / ((m : ℝ) + 1)) :=
    fun m => exists_approx_path_law (hfam m) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  choose μ_raw M_raw Q_raw c0_raw h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using hex
  -- Extract a strictly increasing subsequence with constant root colour `c0`.
  obtain ⟨c0, φ, hφ_mono, hφ_c0⟩ := exists_const_subseq_fin3 c0_raw
  have hinv_zero : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hqdef_zero : Tendsto (fun k : ℕ =>
      (2 : ℝ) / 5 * C_bad * (1 / (10 * ((φ k : ℝ) + 1))) ^ ((1 : ℝ) / 5) +
        1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => (1 : ℝ) / (10 * ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
      have hrew : (fun k : ℕ => (1 : ℝ) / (10 * ((φ k : ℝ) + 1))) =
          fun k => (1 / 10 : ℝ) * (1 / ((φ k : ℝ) + 1)) := by
        ext k; field_simp
      rw [hrew]
      simpa using hinv_zero.const_mul (1 / 10 : ℝ)
    have hrpow : Tendsto (fun k : ℕ => (1 / (10 * ((φ k : ℝ) + 1))) ^ ((1 : ℝ) / 5))
        atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 5))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).continuousAt.tendsto.comp hbase
    rw [Real.zero_rpow (by norm_num)] at hrpow
    simpa using (hrpow.const_mul ((2 : ℝ) / 5 * C_bad)).add hinv_zero
  -- Package into `ApproxPathSeq` and derive `False`.
  let seq : ApproxPathSeq :=
    { μ := fun k => μ_raw (φ k)
      M := fun k => M_raw (φ k)
      Q := fun k => Q_raw (φ k)
      c0 := c0
      root_bad := Eventually.of_forall fun k => by
        have hk_le : k ≤ φ k := hφ_mono.id_le k
        have hinv_le : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
        have hroot := h1 (φ k)
        rw [hφ_c0 k] at hroot
        linarith
      edge_hh_tendsto := fun j col e =>
        squeeze_zero
          (fun k => integral_nonneg fun ω =>
            Phi_nonneg (obsH_mem ω j col _).1 (obsH_mem ω j col _).1 (obsQ_mem ω j col e).1)
          (fun k => h2 (φ k) j col e)
          hinv_zero
      edge_nm_tendsto := fun j col =>
        squeeze_zero
          (fun k => integral_nonneg fun ω =>
            Phi_nonneg (obsN_mem ω j col).1 (obsM_mem ω j col).1 (obsQ_mem ω j col 0).1)
          (fun k => h3 (φ k) j col)
          hinv_zero
      q_deficit_tendsto := fun j col e =>
        squeeze_zero
          (fun k => integral_nonneg fun _ => le_max_left _ _)
          (fun k => h4 (φ k) j col e)
          hqdef_zero
      n_excess_tendsto := fun j col => by
        simp_rw [fun k => h5 (φ k) j col]
        exact tendsto_const_nhds
      mean_h_tendsto := fun j col i =>
        squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using h6 (φ k) j col i) hinv_zero
      mean_m_tendsto := fun j col =>
        squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using h7 (φ k) j col) hinv_zero
      mean_q_tendsto := fun j col => by
        simp_rw [fun k => h8 (φ k) j col]
        exact tendsto_const_nhds
      slack_tendsto := fun j col => by
        simp_rw [fun k => h9 (φ k) j col]
        exact tendsto_const_nhds
      gap_tendsto := fun j col =>
        squeeze_zero
          (fun k => le_max_left _ _)
          (fun k => h10 (φ k) j col)
          hinv_zero }
  exact seq.contradiction

#print axioms exists_approx_path_law
#print axioms contradiction_of_stage_seq_family

end Graham.PathExperiment
