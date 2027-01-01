import NBody.Exponents

/-!
# The integrals of all regions at one scale
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

variable {ι : Type} [Fintype ι] {m : ι → ℝ}

instance : Fintype (Matching ι) := Fintype.ofFinite _

namespace Matching
variable (μ : Matching ι)

/-- The weight of one region as a function on phase space. -/
def cell (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) (z : FullPhase ι) : ℝ≥0∞ :=
  (μ.region hm K v (K*ρ) (K*D)).indicator (fun w => μ.gain v w.1) (μ.chart hm z)

lemma measurable_weight (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) :
    Measurable ((μ.region hm K v ρ D).indicator fun w => μ.gain v w.1) :=
  Measurable.indicator ((μ.measurable_gain v).comp measurable_fst) (μ.measurable_region hm K v ρ D)

lemma measurable_cell (hm : ∀ i, 0 < m i) (K v ρ D : ℝ) : Measurable (μ.cell hm K v ρ D) :=
  (μ.measurable_weight hm K v _ _).comp
    (μ.chart hm).toContinuousLinearEquiv.continuous.measurable

lemma one_le_gain (v : ℝ) (hv : 0 < v) (w : μ.Rest) : 1 ≤ μ.gain v w := by
  unfold gain
  refine Finset.one_le_prod fun f _ => ?_
  rw [pairGain, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ 1/v * ‖(w.1 f).2‖ := by positivity
  linarith

lemma cell_integral (hm : ∀ i, 0 < m i) {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v ρ D : ℝ, 1 ≤ v → 0 < ρ → 0 < D → ∫⁻ z, μ.cell hm K v ρ D z ≤
      ENNReal.ofReal (C * (ρ ^ ((δ:ℝ) - α*(δ-2)/2) * μ.outerSize v D)) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨c,hc,hc'⟩ := μ.chart_integral hm
  obtain ⟨C,hC,hC'⟩ := μ.region_integral hm hK
  refine ⟨c.toReal * (C * (K ^ ((δ:ℝ) - α*(δ-2)/2) * K^δ)), by positivity,
    fun v ρ D hv hρ hD => ?_⟩
  have hv0 : 0 < v := by linarith
  unfold cell
  rw [hc' _ (μ.measurable_weight hm K v _ _)]
  refine (mul_le_mul_right (hC' v (K*ρ) (K*D) hv (by positivity) (by positivity)) c).trans ?_
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : μ.outerSize v (K*D) ≤ K^δ * μ.outerSize v D := by
    unfold outerSize
    have hq : min ((K*D*v) ^ δ) ((K*D*v) ^ min (μ.rest+1) δ) ≤
        K^δ * min ((D*v) ^ δ) ((D*v) ^ min (μ.rest+1) δ) := by
      have hp : 0 < D*v := by positivity
      rw [mul_assoc, mul_pow K _ δ, mul_pow K, mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min le_rfl ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (min_le_right _ _)) (by positivity)
    calc
      _ ≤ (v^2) ^ sumMin δ μ.rest * (K^δ * min ((D*v) ^ δ) ((D*v) ^ min (μ.rest+1) δ)) := by gcongr
      _ = _ := by ring
  rw [Real.mul_rpow hK0.le hρ.le]
  calc
    _ ≤ c.toReal * (C * (K ^ ((δ:ℝ) - α*(δ-2)/2) * ρ ^ ((δ:ℝ) - α*(δ-2)/2) *
        (K^δ * μ.outerSize v D))) := by gcongr
    _ = _ := by ring

end Matching

/-- One constant serves all matchings. -/
lemma cells_integral (hm : ∀ i, 0 < m i) {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (μ : Matching ι) (v ρ D : ℝ), 1 ≤ v → 0 < ρ → 0 < D → ∫⁻ z, μ.cell hm K v ρ D z ≤
      ENNReal.ofReal (C * (ρ ^ ((δ:ℝ) - α*(δ-2)/2) * μ.outerSize v D)) := by
  choose C hC hC' using fun μ : Matching ι => μ.cell_integral hm hK
  refine ⟨∑ μ, C μ, Finset.sum_nonneg fun μ _ => hC μ, fun μ v ρ D hv hρ hD => ?_⟩
  refine (hC' μ v ρ D hv hρ hD).trans (ENNReal.ofReal_le_ofReal ?_)
  have := μ.outerSize_nonneg (show 0 ≤ v by linarith) hD.le
  have h := Finset.single_le_sum (fun μ _ => hC μ) (Finset.mem_univ μ)
  gcongr

/-- The cost bound in the range `ℓ ≤ D ≤ R v`. -/
lemma cost_le_range (k : ℕ) {v D R : ℝ} (hv : 1 < v) (hR : 1 ≤ R) (h₁ : len v ≤ D) (h₂ : D ≤ R*v) :
    cost k v D ≤ R^δ * v ^ max (e₁ k) (max (e₂ k) (e₃ k)) := by
  have hv0 : 0 < v := by linarith
  have hl := len_pos hv0
  have hR' : 1 ≤ R^δ := one_le_pow₀ hR
  have hp : 0 ≤ v ^ max (e₁ k) (max (e₂ k) (e₃ k)) := Real.rpow_nonneg hv0.le _
  rcases le_total D v with h | h
  · exact (cost_le k hv h₁ h).trans (le_mul_of_one_le_left hp hR')
  have hlv : len v ≤ v := (Real.rpow_le_one_of_one_le_of_nonpos hv.le
    (by have := α_pos; rw [neg_nonpos]; positivity)).trans hv.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_le k hv hlv le_rfl) (by positivity))
  have hq : min ((D*v) ^ δ) ((D*v) ^ min (k+1) δ) ≤
      R^δ * min ((v*v) ^ δ) ((v*v) ^ min (k+1) δ) := by
    have hD : D*v ≤ R*(v*v) := by nlinarith
    have hD0 : 0 ≤ D*v := by nlinarith
    rw [mul_min_of_nonneg _ _ (by positivity), ← mul_pow]
    refine min_le_min (pow_le_pow_left₀ hD0 hD _) ((pow_le_pow_left₀ hD0 hD _).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (min_le_right _ _)) (by positivity)
  have hr : D ^ (-(α+3)) ≤ v ^ (-(α+3)) :=
    Real.rpow_le_rpow_of_nonpos hv0 h (by linarith [α_pos])
  have hmin : 0 ≤ min ((v*v) ^ δ) ((v*v) ^ min (k+1) δ) := by positivity
  have hc : 0 ≤ len v^2 / v^2 * D ^ (-(α+3)) * v := by
    have := Real.rpow_nonneg (hv0.le.trans h) (-(α+3))
    positivity
  unfold cost
  calc
    _ ≤ len v ^ ((δ:ℝ) - α*(δ-2)/2) *
        ((v^2) ^ sumMin δ k * (R^δ * min ((v*v) ^ δ) ((v*v) ^ min (k+1) δ))) *
        (len v^2 / v^2 * v ^ (-(α+3)) * v) := by gcongr
    _ = _ := by ring

end NBody
