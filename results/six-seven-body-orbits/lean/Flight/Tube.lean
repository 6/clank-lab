import Flight.Longitudinal
import NBody.Window

/-! # The longitudinal Jacobian and the transverse ball

All formulas are for a fixed nonzero momentum. The conclusion of the
tube estimate has no dependence on a measurable choice of frame. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace

variable [Setting] {p : Space}

set_option synthInstance.maxSize 1024

theorem longitudinal_integral (hp : 0 < ‖p‖) {F : Space → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y, F y) = ENNReal.ofReal ‖p‖ *
      ∫⁻ t : ℝ, ∫⁻ e : (ℝ ∙ axis p)ᗮ, F (t • p + (e : Space)) := by
  let f : ℝ × (ℝ ∙ axis p)ᗮ → ℝ≥0∞ := fun z => F (z.1 • axis p + (z.2 : Space))
  have h : Measurable f := hf.comp (by fun_prop)
  have hu := axis_norm hp
  have hi := (split_preserving hu).lintegral_comp h
  have he : (fun y => f (NBody.split (axis p) y)) = F := by
    funext y
    exact congrArg F (split_sum hu y).symm
  rw [he] at hi
  rw [hi, show (volume : Measure (ℝ × (ℝ ∙ axis p)ᗮ)) = volume.prod volume from rfl,
    lintegral_prod _ h.aemeasurable]
  let g := fun r : ℝ => ∫⁻ e : (ℝ ∙ axis p)ᗮ, f (r,e)
  have hg : Measurable g := Measurable.lintegral_prod_right h
  have hm := Real.smul_map_volume_mul_left hp.ne'
  rw [abs_of_pos hp] at hm
  change (∫⁻ r, g r) = _
  conv => lhs; rw [← hm,lintegral_smul_measure,lintegral_map hg (measurable_const_mul _)]
  simp only [smul_eq_mul,g,f,axis,smul_smul,mul_comm ‖p‖ _,mul_assoc,
    inv_mul_cancel₀ hp.ne', mul_one]

lemma along_add (hp : 0 < ‖p‖) (t : ℝ) (e : (ℝ ∙ axis p)ᗮ) :
    along (t • p + (e : Space)) p = t := by
  have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp e.property
  have h : ⟪axis p,p⟫ = ‖p‖ := by
    rw [axis, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  change ⟪axis p,t • p + (e : Space)⟫ / ‖p‖ = t
  rw [inner_add_right,he,real_inner_smul_right,h,add_zero,mul_div_cancel_right₀ _ hp.ne']

/-- Remove transverse position while retaining longitudinal dependence,
e.g. a shear by the parameter t. -/
theorem tube_integral (hp : 0 < ‖p‖) {R : ℝ} (hR : 0 ≤ R)
    {F : Space → ℝ≥0∞} (hf : Measurable F) (G : ℝ → ℝ≥0∞)
    (h : ∀ y, F y ≤ (closedBall (0 : Space) R).indicator (fun _ => G (along y p))
      (y - along y p • p)) :
    (∫⁻ y, F y) ≤ ENNReal.ofReal ‖p‖ *
      ((∫⁻ t, G t) * ENNReal.ofReal (R^(Setting.d-1) * ballVolume (Setting.d-1))) := by
  have : Fact (finrank ℝ Space = Setting.d-1+1) :=
    ⟨by rw [finrank_space]; have := Setting.two_le; omega⟩
  have hd : finrank ℝ (ℝ ∙ axis p)ᗮ = Setting.d-1 :=
    Submodule.finrank_orthogonal_span_singleton
      (norm_ne_zero_iff.mp (by rw [axis_norm hp]; norm_num))
  rw [longitudinal_integral hp hf,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine lintegral_mono fun t => ?_
  rw [← volume_closed_ball hd 0 hR,← setLIntegral_const,← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun e => (h _).trans ?_
  rw [along_add hp,add_sub_cancel_left]
  simp only [indicator,mem_closedBall,dist_zero_right,Submodule.norm_coe]
  split <;> exact le_rfl

end SixSeven.Flight
