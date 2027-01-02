import Common.Ending
import NBody.NewtonOccupation

/-! Appendix A, occupation. The exceptional set quantifies over all regular
initial segments, so no choice of stopping time has to be measurable. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped Topology ENNReal
set_option synthInstance.maxSize 1024

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {T : ℝ}

def OverBudget (m : Fin n → ℝ) (T r : ℝ) (G : FullPhase (Fin n) → ℝ≥0∞) :
    Set (FullPhase (Fin n)) :=
  {z | ∃ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ ENNReal.ofReal r < ∫⁻ t in Icc 0 τ, G (q t,u t)}

lemma overBudget_le (hm : ∀ i, 0 < m i) {G : FullPhase (Fin n) → ℝ≥0∞}
    (hG : Measurable G) {r : ℝ} (hr : 0 < r)
    (h : (∫⁻ y, G y) * ENNReal.ofReal T ≤ ENNReal.ofReal (r^2)) :
    volume (OverBudget m T r G) ≤ ENNReal.ofReal r := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← sq, ← ENNReal.ofReal_pow hr.le]
  refine (newton_occupation hm hG ?_).trans h
  rintro z ⟨τ,q,u,hτ,hz,hq,hi⟩
  exact ⟨τ,q,u,hτ,hz,hq,hi.le⟩

theorem occupation_small (hm : ∀ i, 0 < m i)
    {G : ℝ → FullPhase (Fin n) → ℝ≥0∞} {δ : ℝ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ v in atTop, Measurable (G v) ∧
      (∫⁻ y, G v y) * ENNReal.ofReal T ≤ ENNReal.ofReal (δ v)) :
    ∃ (r : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
      Tendsto r atTop (𝓝 0) ∧ Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
      ∀ᶠ v in atTop, 0 < r v ∧ ∀ z ∉ bad v, ∀ τ ∈ Icc 0 T,
        ∀ q u : ℝ → Config (Fin n), (q 0,u 0) = z → Regular m q u (Icc 0 τ) →
          (∫⁻ t in Icc 0 τ, G v (q t,u t)) ≤ ENNReal.ofReal (r v) := by
  let r := fun v : ℝ => Real.sqrt (max (δ v) v⁻¹)
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [max_self, Real.sqrt_zero] using (hd.max tendsto_inv_atTop_zero).sqrt
  have hp : ∀ᶠ v in atTop, 0 < r v := by
    filter_upwards [eventually_gt_atTop 0] with v hv
    exact Real.sqrt_pos.mpr (lt_max_of_lt_right (inv_pos.mpr hv))
  refine ⟨r,fun v => OverBudget m T (r v) (G v),ht,?_,?_⟩
  · have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h,hp] with v hv hr
    refine overBudget_le hm hv.1 hr (hv.2.trans (ENNReal.ofReal_le_ofReal ?_))
    unfold r
    rw [Real.sq_sqrt (Real.sqrt_pos.mp hr).le]
    exact le_max_left _ _
  · filter_upwards [hp] with v hv
    exact ⟨hv,fun z hz τ hτ q u he hq => le_of_not_gt fun hi =>
      hz ⟨τ,q,u,hτ,he,hq,hi⟩⟩

end SixSeven
