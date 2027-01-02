import Flight.Tube
import Flight.Shear

/-! # Fraction of a momentum ball cut out by a translated F-edge test -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 1024

variable [Setting]

def edgeWindow (X u : Space) (θ W B : ℝ) : Set Space :=
  {p | ‖p‖ ≤ W ∧ ∀ a c : Space, ‖a‖ = 1 → ‖c‖ = 1 →
    |wedge X (u + θ • p) a c| ≤ B}

lemma closed_edgeWindow (X u : Space) (θ W B : ℝ) : IsClosed (edgeWindow X u θ W B) := by
  simp only [edgeWindow,ofPred_and,ofPred_forall]
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (by unfold wedge; fun_prop) continuous_const

theorem edge_volume {X : Space} (u : Space) {θ W B : ℝ}
    (hx : 0 < ‖X‖) (hθ : θ ≠ 0) (hw : 0 ≤ W) (hb : 0 ≤ B) :
    volume (edgeWindow X u θ W B) ≤
      min (ENNReal.ofReal (W^Setting.d * ballVolume Setting.d))
        (ENNReal.ofReal (2*W) * ENNReal.ofReal
          ((2*(B/|θ|)/‖X‖)^(Setting.d-1) * ballVolume (Setting.d-1))) := by
  apply le_min
  · rw [← volume_closed_ball finrank_space 0 hw]
    exact measure_mono fun _ h => mem_closedBall_zero_iff.mpr h.1
  let e := axis X
  have he := axis_norm hx
  have : Fact (finrank ℝ Space = Setting.d-1+1) :=
    ⟨by rw [finrank_space]; have := Setting.two_le; omega⟩
  have hd : finrank ℝ (ℝ ∙ e)ᗮ = Setting.d-1 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by rw [he]; norm_num))
  let φ := fun w : (ℝ ∙ e)ᗮ => -(‖X‖ * ⟪u,(w : Space)⟫) / θ
  let S := {ξ : (ℝ ∙ e)ᗮ | ∀ w, ‖w‖ = 1 → |‖X‖ * ⟪ξ,w⟫ - φ w| ≤ B / |θ|}
  have hS : IsClosed S := by
    simp only [S,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have ht : edgeWindow X u θ W B ⊆ (NBody.split e) ⁻¹' (Icc (-W) W ×ˢ S) := by
    intro p hp
    refine ⟨abs_le.mp ((split_fst_le he p).trans hp.1),?_⟩
    intro w hw'
    have hor : ⟪X,(w : Space)⟫ = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
      change ⟪‖X‖⁻¹ • X,(w : Space)⟫ = 0 at h
      rw [real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_pos.mpr hx).ne'
    have he' : ⟪X,e⟫ = ‖X‖ := by
      rw [show e = ‖X‖⁻¹ • X from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    rw [le_div_iff₀ (abs_pos.mpr hθ),← abs_mul]
    refine le_trans (le_of_eq (congrArg abs ?_)) (hp.2 e w he hw')
    rw [wedge,hor,he',inner_add_left,real_inner_smul_left,split_inner p w]
    unfold φ
    field_simp
    ring
  refine (measure_mono ht).trans ?_
  rw [(split_preserving he).measure_preimage
    (measurableSet_Icc.prod hS.measurableSet).nullMeasurableSet,
    show (volume : Measure (ℝ × (ℝ ∙ e)ᗮ)) = volume.prod volume from rfl,
    Measure.prod_prod,Real.volume_Icc,sub_neg_eq_add,← two_mul]
  exact mul_le_mul_of_nonneg_left (volume_pairing_le hd hx (div_nonneg hb (abs_nonneg θ)) φ) bot_le

lemma unit_wedge (x v a c : Space) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
    |wedge x v a c| ≤ 2 * ‖x‖ * ‖v‖ := by
  have h (p u : Space) (hu : ‖u‖ = 1) : |⟪p,u⟫| ≤ ‖p‖ := by
    simpa [hu] using abs_real_inner_le_norm p u
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,mul_assoc,two_mul]
  exact add_le_add (mul_le_mul (h x a ha) (h v c hc) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (h x c hc) (h v a ha) (abs_nonneg _) (norm_nonneg _))

lemma corrected_window (X u y p : Space) {W B k μ : ℝ} (hμ : 0 < μ)
    (hp : ‖p‖ ≤ W) (h : ∀ a c : Space, ‖a‖ = 1 → ‖c‖ = 1 →
      |wedge (X - k • y) (u - (k/μ) • p) a c| ≤ B) :
    p ∈ edgeWindow (X - (μ*along y p) • u) u (-(k/μ)) W
      (B + |k| * (2 * ‖y - along y p • p‖ * ‖u - (k/μ) • p‖)) := by
  refine ⟨hp,fun a c ha hc => ?_⟩
  rw [neg_smul,← sub_eq_add_neg,corrected_wedge X u p (y - along y p • p) a c k _ μ hμ,
    add_sub_cancel]
  refine (abs_add_le _ _).trans (add_le_add (h _ _ ha hc) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (unit_wedge _ _ _ _ ha hc) (abs_nonneg k)

end SixSeven.Flight
