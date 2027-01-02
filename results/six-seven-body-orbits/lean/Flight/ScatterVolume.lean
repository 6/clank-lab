import Flight.Scattering
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Volume change under the comparison momentum map -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Module
open scoped ENNReal NNReal

theorem volume_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f : E → E} {A : Set E}
    {K : ℝ≥0} (hf : LipschitzOnWith K f A) :
    volume (f '' A) ≤ (K : ℝ≥0∞) ^ finrank ℝ E * volume A := by
  have h := hf.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
  rw [ENNReal.rpow_natCast] at h
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E)
    (Measure.hausdorffMeasure (finrank ℝ E)),Measure.smul_apply,Measure.smul_apply,
    ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm ((K : ℝ≥0∞) ^ finrank ℝ E)]
  exact mul_le_mul_right h _

variable [Setting]

theorem scatter_map_le (hα : α = 1) {b : PairMass} {y : Space} {w : ℝ}
    (hw : 0 < w) (hs : 10240*b.total ≤ ‖y‖ * w^2) :
    Measure.map (fun p => scatter b (y,p)) (volume.restrict (cone b y w)) ≤
      ((2:ℝ≥0∞) ^ finrank ℝ Space) • volume := by
  let f := fun p => scatter b (y,p)
  let D := cone b y w
  have hf : Measurable f := (measurable_scatter b).comp (measurable_const.prodMk measurable_id)
  have hi : InjOn f D := by
    intro p hp q hq he
    have h : ‖p-q‖ ≤ 2 * ‖f p - f q‖ := scatter_inverse hα hw hs hp hq
    rw [he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let g := Function.invFunOn f D
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.smul_apply,smul_eq_mul]
  have hl : LipschitzOnWith 2 g (B ∩ f '' D) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨_,p,hp,rfl⟩ _ ⟨_,q,hq,rfl⟩
    change ‖Function.invFunOn f D (f p) - Function.invFunOn f D (f q)‖ ≤ _
    rw [hi.leftInvOn_invFunOn hp,hi.leftInvOn_invFunOn hq,NNReal.coe_ofNat]
    exact scatter_inverse hα hw hs hp hq
  have hsub : f ⁻¹' B ∩ D ⊆ g '' (B ∩ f '' D) :=
    fun p hp => ⟨f p,⟨hp.1, p,hp.2,rfl⟩,hi.leftInvOn_invFunOn hp.2⟩
  refine (measure_mono hsub).trans ((volume_image hl).trans ?_)
  rw [ENNReal.coe_ofNat]
  exact mul_le_mul_right (measure_mono inter_subset_left) _

theorem scatter_integral (hα : α = 1) {b : PairMass} {y : Space} {w : ℝ}
    (hw : 0 < w) (hs : 10240*b.total ≤ ‖y‖ * w^2) {G : Space → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ p in cone b y w, G (scatter b (y,p))) ≤
      (2:ℝ≥0∞) ^ finrank ℝ Space * ∫⁻ p, G p := by
  have hf : Measurable (fun p => scatter b (y,p)) :=
    (measurable_scatter b).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hg hf]
  exact (lintegral_mono' (scatter_map_le hα hw hs) le_rfl).trans_eq
    (lintegral_smul_measure _ G)

end SixSeven.Flight
