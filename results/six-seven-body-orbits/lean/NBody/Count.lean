import NBody.Region

/-!
# The phase space integral of one region
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter Module
open scoped RealInnerProductSpace Topology ENNReal

section Products
variable {P : Type} [MeasureSpace P] [SigmaFinite (volume : Measure P)]

lemma lintegral_fin_prod (n : ℕ) (g : Fin n → P → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ w : Fin n → P, ∏ i, g i (w i) = ∏ i, ∫⁻ x, g i x := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    have h₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).symm
    rw [← h₁.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
      Fin.prod_univ_succ, ← ih (fun i => g i.succ) (fun i => hg _), Measure.volume_eq_prod,
      ← lintegral_prod_mul (hg 0).aemeasurable (Finset.measurable_fun_prod _ fun i _ =>
        (hg i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- The integral of a product of functions of separate variables. -/
lemma lintegral_pi_prod {κ : Type} [Fintype κ] (g : κ → P → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ w : κ → P, ∏ i, g i (w i) = ∏ i, ∫⁻ x, g i x := by
  let e := Fintype.equivFin κ
  have h := volume_measurePreserving_piCongrLeft (fun _ : κ => P) e.symm
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), ← e.symm.prod_comp,
    ← lintegral_fin_prod _ (fun i => g (e.symm i)) (fun i => hg _)]
  refine lintegral_congr fun w => ?_
  rw [← e.symm.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  exact Equiv.piCongrLeft_apply_apply (fun _ : κ => P) e.symm w i

end Products

variable [Setting]

local notation "δ" => Setting.d

namespace Matching
variable {ι : Type} [Fintype ι] (μ : Matching ι) {m : ι → ℝ}

/-- The size of the outer volume at speed `v` and gap `D`. -/
def outerSize (v D : ℝ) : ℝ :=
  (v^2) ^ sumMin δ μ.rest * min ((D*v) ^ δ) ((D*v) ^ min (μ.rest+1) δ)

lemma outerSize_nonneg {v D : ℝ} (hv : 0 ≤ v) (hD : 0 ≤ D) : 0 ≤ μ.outerSize v D := by
  unfold outerSize
  positivity

lemma restSet_integral (m : ι → ℝ) {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v D : ℝ, 1 ≤ v → 0 < D →
      ∫⁻ w, (μ.restSet m K v D).indicator (μ.gain v) w ≤ ENNReal.ofReal (C * μ.outerSize v D) := by
  have hK0 : 0 < K := by linarith
  have hb := ballVolume_nonneg δ
  choose c hc hc' using fun f : μ.F => pairSet_integral m hK (f : ι × ι)
  obtain ⟨O, hO, hO'⟩ := outer_volume hK0.le μ.rest
  let B := (K^δ * ballVolume δ)^2
  refine ⟨(∏ f, c f) * (B * (O * ((K^2) ^ sumMin δ μ.rest * K ^ δ))), ?_, fun v D hv hD => ?_⟩
  · have := Finset.prod_nonneg (s := Finset.univ) fun f _ => hc f
    positivity
  have hv0 : 0 < v := by linarith
  let cm : Set PairPhase := {z | ‖z.1‖ ≤ K ∧ ‖z.2‖ ≤ K}
  have hcm : MeasurableSet cm := by
    simp only [cm, ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hout := (isClosed_outerSet μ.rest (K*v) (K*v) D K).measurableSet
  let g (f : μ.F) : PairPhase → ℝ≥0∞ := (pairSet m K v f).indicator (pairGain v)
  have hg (f : μ.F) : Measurable (g f) :=
    (measurable_pairGain v).indicator (measurable_pairSet m K v f)
  have he (w : μ.Rest) : (μ.restSet m K v D).indicator (μ.gain v) w ≤
      (∏ f, g f (w.1 f)) * (cm.indicator 1 w.2.1 *
        (outerSet μ.rest (K*v) (K*v) D K).indicator 1 w.2.2) := by
    by_cases hw : w ∈ μ.restSet m K v D
    · rw [indicator_of_mem hw, indicator_of_mem (show w.2.1 ∈ cm from hw.2.1), indicator_of_mem hw.2.2]
      simp only [Pi.one_apply, mul_one, gain]
      refine le_of_eq (Finset.prod_congr rfl fun f _ => ?_)
      exact (indicator_of_mem (hw.1 f) _).symm
    · rw [indicator_of_notMem hw]
      exact bot_le
  have hmg : Measurable fun w : μ.F → PairPhase => ∏ f, g f (w f) :=
    Finset.measurable_fun_prod _ fun f _ => (hg f).comp (measurable_pi_apply f)
  have h1 : Measurable (cm.indicator (1 : PairPhase → ℝ≥0∞)) := measurable_one.indicator hcm
  have h2 : Measurable ((outerSet μ.rest (K*v) (K*v) D K).indicator
    (1 : (Fin (μ.rest+1) → PairPhase) → ℝ≥0∞)) := measurable_one.indicator hout
  refine (lintegral_mono he).trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod_mul
      (f := fun w : μ.F → PairPhase => ∏ f, g f (w f))
      (g := fun w : PairPhase × (Fin (μ.rest+1) → PairPhase) => cm.indicator 1 w.1 *
        (outerSet μ.rest (K*v) (K*v) D K).indicator 1 w.2) hmg.aemeasurable
    ((h1.comp measurable_fst).mul (h2.comp measurable_snd)).aemeasurable, Measure.volume_eq_prod,
    lintegral_prod_mul h1.aemeasurable h2.aemeasurable, lintegral_indicator_one hcm,
    lintegral_indicator_one hout, lintegral_pi_prod g hg]
  have b₁ : ∏ f, ∫⁻ z, g f z ≤ ENNReal.ofReal (∏ f, c f) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun f _ => hc f]
    exact Finset.prod_le_prod fun f _ => hc' f v hv
  have b₂ : volume cm ≤ ENNReal.ofReal B := by
    have hs : cm ⊆ Metric.closedBall (0:Space) K ×ˢ Metric.closedBall (0:Space) K :=
      fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩
    refine (measure_mono hs).trans_eq ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_closed_ball finrank_space _ hK0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have b₃ : volume (outerSet μ.rest (K*v) (K*v) D K) ≤
      ENNReal.ofReal (O * ((K^2) ^ sumMin δ μ.rest * K ^ δ) * μ.outerSize v D) := by
    refine (hO' (by positivity) (by positivity) hD).trans (ENNReal.ofReal_le_ofReal ?_)
    have hp : 0 < D*v := by positivity
    have hq : min ((D*(K*v)) ^ δ) ((D*(K*v)) ^ min (μ.rest+1) δ) ≤
        K^δ * min ((D*v) ^ δ) ((D*v) ^ min (μ.rest+1) δ) := by
      rw [show D*(K*v) = K*(D*v) by ring, mul_pow K _ δ, mul_pow K, mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min le_rfl ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (min_le_right _ _)) (by positivity)
    calc
      _ ≤ O * ((K*v*(K*v)) ^ sumMin δ μ.rest *
          (K^δ * min ((D*v) ^ δ) ((D*v) ^ min (μ.rest+1) δ))) := by gcongr
      _ = _ := by
        rw [outerSize, show K*v*(K*v) = K^2*v^2 by ring, mul_pow (K^2)]
        ring
  have hp := Finset.prod_nonneg (s := Finset.univ) fun f _ => hc f
  have hs := μ.outerSize_nonneg hv0.le hD.le
  refine (mul_le_mul' b₁ (mul_le_mul' b₂ b₃)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp]
  congr 1
  ring

/-- **The integral of one region.** Uniform in `v ≥ 1` and in the two distances. -/
theorem region_integral (hm : ∀ i, 0 < m i) {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v ρ D : ℝ, 1 ≤ v → 0 < ρ → 0 < D →
      ∫⁻ w, (μ.region hm K v ρ D).indicator (fun w => μ.gain v w.1) w ≤
        ENNReal.ofReal (C * (ρ ^ ((δ:ℝ) - α*(δ-2)/2) * μ.outerSize v D)) := by
  have hK0 : 0 < K := by linarith
  have hw := windowConst_nonneg
  obtain ⟨C, hC, hC'⟩ := μ.restSet_integral m hK
  let c := windowConst * K^(δ-2) * (4*K)
  refine ⟨c * C, by positivity, fun v ρ D hv hρ hD => ?_⟩
  have hv0 : 0 < v := by linarith
  have hs := μ.outerSize_nonneg hv0.le hD.le
  have hmr := μ.measurable_region hm K v ρ D
  have hmg : Measurable fun w : μ.Model => μ.gain v w.1 :=
    (μ.measurable_gain v).comp measurable_fst
  rw [Measure.volume_eq_prod, lintegral_prod _ (hmg.indicator hmr).aemeasurable]
  have hin (w : μ.Rest) : ∫⁻ z, (μ.region hm K v ρ D).indicator (fun w => μ.gain v w.1) (w,z) ≤
      ENNReal.ofReal (c * ρ ^ ((δ:ℝ) - α*(δ-2)/2)) *
        (μ.restSet m K v D).indicator (μ.gain v) w := by
    let S : Set PairPhase := {z | (w,z) ∈ μ.region hm K v ρ D}
    have hS : MeasurableSet S := measurable_prodMk_left hmr
    have he : ∫⁻ z, (μ.region hm K v ρ D).indicator (fun w => μ.gain v w.1) (w,z) =
        μ.gain v w * volume S := by
      rw [← setLIntegral_const, ← lintegral_indicator hS]
      rfl
    rw [he]
    by_cases hr : w ∈ μ.restSet m K v D
    swap
    · have : S = ∅ := eq_empty_of_forall_notMem fun z hz => hr hz.1
      simp [this]
    rw [indicator_of_mem hr, mul_comm]
    gcongr
    have h := pair_window (ρ := ρ) (b := K) (w := 4*K) (κ := 0) hρ.le hK0.le (by positivity) le_rfl
      hS (fun x => -(2*K) - 2 * μ.chartEnergy hm (w,(x,0))) (by
        rintro x p ⟨-,h₁,h₂,h₃⟩
        rw [μ.chartEnergy_split] at h₃
        have h := abs_le.mp h₃
        exact ⟨h₁,h₂,by linarith,by linarith⟩)
    simp only [zero_mul, add_zero, ENNReal.ofReal_one, setLIntegral_one] at h
    exact h
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hC' v D hv hD) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Matching

end NBody
