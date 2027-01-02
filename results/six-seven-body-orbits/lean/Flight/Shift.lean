import Flight.Aperture

/-! # Sheared frame and uniform edge error allowances -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (d : Triple n) (hm : ∀ i, 0 < m i)
    {c C v z H t : ℝ} {q u : Config (Fin n)}

def frameBound (H C : ℝ) := enlarged H C + H

lemma in_frame (hv : 1 ≤ v) (hC : 0 < C) (hH : 0 ≤ H) (ht : |t| ≤ 1)
    (hw : 2*(C*v) ≤ width v) (he : ConservedBounds m H q u)
    (ho : outgoing hm c C v d (q,u)) :
    Frame (d.mass hm) (frameBound H C) (width v)
      (shear t (d.merged hm q,d.merged hm u)) := by
  obtain ⟨_,_,_,_,_,hj,⟨hq,hu,ho'⟩,_⟩ := ho
  have hq' := merged_norm d hm (show d.OuterBound hm q (C*v) from ⟨hq,fun i hi => (ho' i hi).1⟩)
  have hu' := merged_norm d hm (show d.OuterBound hm u (C*v) from ⟨hu,fun i hi => (ho' i hi).2⟩)
  have hb : H ≤ enlarged H C := le_add_of_nonneg_right (by positivity)
  have hs : H ≤ frameBound H C := hb.trans (le_add_of_nonneg_right hH)
  refine ⟨?_,?_,?_,?_⟩
  · have eq {ι : Type} [Fintype ι] (r : ι → ℝ) (x y : Config ι) :
        moment r (x-t • y) = moment r x - t • moment r y := by
      simp only [moment,Pi.sub_apply,Pi.smul_apply,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,
        smul_comm t]
    simp only [shear,eq,merged_moment]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (he.center.trans hb)
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans he.momentum)
  · simp only [shear,merged_moment]; exact he.momentum.trans hs
  · intro e f he' hf
    rw [shear_spin]
    refine (d.merged_bound hm hj e f he' hf (he.spin e f he' hf)).trans
      (le_trans ?_ (le_add_of_nonneg_right hH))
    have hl : lam n v ≤ 1 := by
      rw [lam_eq n (zero_lt_one.trans_le hv)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hv (by unfold eps;split <;> norm_num)
    unfold enlarged
    gcongr
    exact mul_le_of_le_one_right hC.le hl
  · simp only [shear,Prod.norm_def]
    refine max_le ((norm_sub_le _ _).trans ?_) (hu'.trans (by linarith [norm_nonneg (d.merged hm u)]))
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add hq' ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hu')).trans
      (by linarith)

structure Allow (n : ℕ) (μ C v z : ℝ) : Prop where
  cap : 2*(C*v) ≤ width v
  speed : 2*(C*v) + 1/μ * (2*(C*v)) ≤ width v
  time : μ * span n v z ≤ 1
  drift : μ * span n v z * width v ≤ 1/2
  slow : μ * span n v z * speedCut v ≤ 1
  wedge : 2 * aperture n v z * width v ≤ 1

lemma allow {μ : ℝ} (hμ : 0 < μ) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → Allow n μ C v z := by
  filter_upwards [up_const μ hμ.le,up_const (2*C) (by positivity),
    up_const (2*C+1/μ*(2*C)) (by positivity),down_const (1/2) (by norm_num)]
    with v hu hc hs hh z b
  have h := b.toBase
  have ha : 0.75 ≤ SixSeven.a n := by unfold SixSeven.a; split <;> norm_num
  have he : eps n ≤ 0.004 := by unfold eps; split <;> norm_num
  have := b.lo
  have ht := h.um hu (h.up (-SixSeven.a n-z+0.0003))
  refine ⟨?_,?_,h.le ht h.d1 (by linarith),h.le (h.um ht (h.up _)) hh (by linarith),
    h.le (h.um ht (h.up _)) h.d1 (by linarith),h.le (h.um (h.um h.two (h.up _))
      (h.up _)) h.d1 (by linarith)⟩
  · rw [←mul_assoc]; exact h.le (h.um hc h.high) (h.down _) (by norm_num)
  · rw [←mul_assoc,←mul_assoc,←add_mul]
    exact h.le (h.um hs h.high) (h.down _) (by norm_num)

end SixSeven.Flight.Twin
