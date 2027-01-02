import NBody.Cells
import Flight.Spatial

/-! # Matching regions with a wider distinguished-pair momentum shell

The extra factor applies only to the distinguished momentum. The rest
of the chart, including the angular box, keeps the fixed NBody bounds.
Adapted from NBody.Region and NBody.Count. -/

noncomputable section
namespace SixSeven.Flight
open NBody NBody.Matching Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 4096
local notation "δ" => Setting.d

variable [Setting] {ι : Type} [Fintype ι] {m : ι → ℝ}
  (μ : Matching ι) (hm : ∀ i, 0 < m i)

def wide (hm : ∀ i, 0 < m i) (K v ρ D B : ℝ) : Set μ.Model :=
  {w | w.1 ∈ μ.restSet m K v D ∧ ‖w.2.1‖ ≤ ρ ∧ ‖w.2.2‖ ≤ K * B * ‖w.2.1‖ ^ (-(α/2)) ∧
    |μ.chartEnergy hm w| ≤ K}

lemma measurable_wide (hm : ∀ i, 0 < m i) (K v ρ D B : ℝ) :
    MeasurableSet (wide μ hm K v ρ D B) := by
  simp only [wide, ofPred_and]
  exact ((μ.measurable_restSet m K v D).preimage measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (continuous_abs.measurable.comp (μ.measurable_chartEnergy hm)) measurable_const)))

theorem wide_integral (hm : ∀ i, 0 < m i) {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v ρ D B : ℝ, 0 ≤ B → 1 ≤ v → 0 < ρ → 0 < D →
      ∫⁻ w, (wide μ hm K v ρ D B).indicator (fun w => μ.gain v w.1) w ≤
        ENNReal.ofReal (C * B^(δ-2) * (ρ ^ ((δ:ℝ) - α*(δ-2)/2) * μ.outerSize v D)) := by
  have hK0 : 0 < K := by linarith
  have hw := windowConst_nonneg
  obtain ⟨C, hC, hC'⟩ := μ.restSet_integral m hK
  let c := windowConst * K^(δ-2) * (4*K)
  refine ⟨c * C, by positivity, fun v ρ D B hB hv hρ hD => ?_⟩
  have hv0 : 0 < v := by linarith
  have hs := μ.outerSize_nonneg hv0.le hD.le
  have hmr := measurable_wide μ hm K v ρ D B
  have hmg : Measurable fun w : μ.Model => μ.gain v w.1 :=
    (μ.measurable_gain v).comp measurable_fst
  rw [Measure.volume_eq_prod, lintegral_prod _ (hmg.indicator hmr).aemeasurable]
  have hin (w : μ.Rest) : ∫⁻ z, (wide μ hm K v ρ D B).indicator (fun w => μ.gain v w.1) (w,z) ≤
      ENNReal.ofReal (c * B^(δ-2) * ρ ^ ((δ:ℝ) - α*(δ-2)/2)) *
        (μ.restSet m K v D).indicator (μ.gain v) w := by
    let S : Set PairPhase := {z | (w,z) ∈ wide μ hm K v ρ D B}
    have hS : MeasurableSet S := measurable_prodMk_left hmr
    have he : ∫⁻ z, (wide μ hm K v ρ D B).indicator (fun w => μ.gain v w.1) (w,z) =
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
    have h := pair_window (ρ := ρ) (b := K*B) (w := 4*K) (κ := 0) hρ.le (by positivity) (by positivity) le_rfl
      hS (fun x => -(2*K) - 2 * μ.chartEnergy hm (w,(x,0))) (by
        rintro x p ⟨-,h₁,h₂,h₃⟩
        rw [μ.chartEnergy_split] at h₃
        have h := abs_le.mp h₃
        exact ⟨h₁,h₂,by linarith,by linarith⟩)
    simp only [zero_mul, add_zero, ENNReal.ofReal_one, setLIntegral_one] at h
    rw [mul_pow] at h
    convert h using 2
    unfold c; ring
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hC' v D hv hD) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


end SixSeven.Flight
