import NBody.Outer

/-! Appendix A. The center of the angular window may depend on all
variables already fixed. The distinguished final pair of vectors can
also be restricted to an arbitrary measurable set. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Metric
open scoped ENNReal
set_option synthInstance.maxSize 1024

variable [Setting]
local notation "d" => Setting.d

def radii (k : ℕ) (W U : ℝ) : Fin (k+1) → ℝ := Fin.snoc (fun _ => W) U

lemma restrict_last {H W U V : ℝ} (hH : 0 ≤ H) (k : ℕ) (a : Space → Space → ℝ)
    (hW : 0 < W) (hV : 0 < V) {S : Set (Space × Space)} (hS : MeasurableSet S) :
    volume (spinSet (radii k W U) V H a ∩ {z | z (Fin.last k) ∈ S}) ≤
      ENNReal.ofReal (spinConst H d k * (W*V) ^ sumMin d k) * volume S := by
  have hm : MeasurableSet (spinSet (radii k W U) V H a ∩ {z | z (Fin.last k) ∈ S}) := (isClosed_spinSet (radii k W U) V H a).measurableSet.inter
    (hS.preimage (measurable_pi_apply (Fin.last k)))
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Space × Space) (Fin.last k)
  rw [← hp.symm.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hm), ← setLIntegral_const,
    ← lintegral_indicator hS]
  refine lintegral_mono fun x => ?_
  have hs (y : Fin k → Space × Space) (hy : y ∈ Prod.mk x ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Space × Space)
        (Fin.last k)).symm ⁻¹' (spinSet (radii k W U) V H a ∩ {z | z (Fin.last k) ∈ S}))) :
      (Fin.snoc y x : Fin (k+1) → Space × Space) ∈ spinSet (radii k W U) V H a ∧ x ∈ S := by
    change (Fin.insertNth (Fin.last k) x y : Fin (k+1) → Space × Space) ∈
      spinSet (radii k W U) V H a ∩ {z | z (Fin.last k) ∈ S} at hy
    simpa using hy
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have h := volume_spinSet_le hH d k Space finrank_space (fun _ => W) V
      (fun u w => a u w - wedge x.1 x.2 u w) (fun _ => hW) hV
    rw [prod_const_radii] at h
    refine (measure_mono fun y hy => ?_).trans h
    obtain ⟨⟨hb,ha⟩,_⟩ := hs y hy
    refine ⟨fun i => by simpa [radii] using hb i.castSucc, fun u w hu hw => ?_⟩
    have h' := ha u w hu hw
    rw [Fin.sum_univ_castSucc] at h'
    simpa [sub_sub_eq_add_sub] using h'
  · rw [indicator_of_notMem hx, nonpos_iff_eq_zero]
    exact measure_mono_null (t := ∅) (fun y hy => (hx (hs y hy).2).elim) measure_empty

lemma angular_short {H W U V : ℝ} (hH : 0 ≤ H) (k : ℕ) (a : Space → Space → ℝ)
    (hW : 0 < W) (hV : 0 < V) (hU : 0 < U) :
    volume (spinSet (radii k W U) V H a) ≤ ENNReal.ofReal
      (spinConst H d k * ballVolume d ^ 2 * ((W*V) ^ sumMin d k * (U*V) ^ d)) := by
  have hc := spinConst_nonneg hH d k
  have hb := ballVolume_nonneg d
  refine (measure_mono ?_).trans ((restrict_last (U := U) hH k a hW hV
    ((measurableSet_closedBall (x := (0:Space)) (ε := U)).prod
      (measurableSet_closedBall (x := (0:Space)) (ε := V)))).trans_eq ?_)
  · intro z hz
    exact ⟨hz,by simpa [radii] using hz.1 (Fin.last k)⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_closed_ball finrank_space _ hU.le,
      volume_closed_ball finrank_space _ hV.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

theorem angular_volume {H : ℝ} (hH : 0 ≤ H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Space → Space → ℝ) {W U V : ℝ}, 0 < W → 0 < V → 0 < U →
      volume (spinSet (radii k W U) V H a) ≤ ENNReal.ofReal
        (C * ((W*V) ^ sumMin d k * min ((U*V)^d) ((U*V)^min (k+1) d))) := by
  have h₁ := spinConst_nonneg hH d k
  have h₂ := spinConst_nonneg hH d (k+1)
  have hb := ballVolume_nonneg d
  refine ⟨spinConst H d k * ballVolume d ^ 2 + spinConst H d (k+1),by positivity,
    fun a {W U V} hW hV hU => ?_⟩
  rcases le_total ((U*V)^d) ((U*V)^min (k+1) d) with h | h
  · rw [min_eq_left h]
    exact (angular_short hH k a hW hV hU).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) (by positivity)))
  · rw [min_eq_right h]
    have hR : ∀ i, 0 < radii k W U i := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [radii,hW,hU]
    have hr := volume_spinSet_le hH d (k+1) Space finrank_space (radii k W U) V a hR hV
    rw [Fin.prod_univ_castSucc] at hr
    simp only [radii, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      prod_const_radii] at hr
    exact hr.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))

end SixSeven
