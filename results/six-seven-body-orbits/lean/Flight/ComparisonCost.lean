import Flight.Dipole

/-! # Mutual-force and tail bounds on the actual prefix -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology

variable [Setting] {Y U X V : ℝ → Space} {M b B : ℝ} {P : Space}

lemma inverse_cost {f : ℝ → Space} {r w A : ℝ} (hr : 0 < r) (hw : 0 < w) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hf : ∀ t ∈ Icc 0 b, ‖f t‖ ≤ A/(r+t*w)^2) :
    Cost b f (A/(w*r)) := by
  refine ⟨fun t => A/(r+t*w)^2, continuousOn_const.div (by fun_prop)
    (fun t ht => by have := ht.1; positivity),hf,?_⟩
  simpa using integral_inverse_sq hr hw hA le_rfl hb

namespace Escape

lemma tracking (h : Escape M Y U) (hα : α = 1) (hB : 0 ≤ B) (hs : 4*B ≤ ‖U 0‖)
    (hb : 0 ≤ b) (hz : X 0 = Y 0)
    (hx : ∀ t ∈ Icc 0 b, HasDerivAt X (V t) t)
    (hv : ∀ t ∈ Icc 0 b, ‖V t-U t‖ ≤ B) :
    (∀ t ∈ Icc 0 b, (‖Y 0‖ + t*‖U 0‖)/4 ≤ ‖X t‖) ∧
    Cost b (fun t => grav (X t)) (16/(‖U 0‖ * ‖Y 0‖)) ∧
    Cost b (fun t => grav (X t) - grav (Y t)) (20480*B/(‖U 0‖^2*‖Y 0‖)) := by
  have hr := h.rpos
  have hw := h.wpos
  have hd (t) (ht : t ∈ Icc 0 b) : ‖X t-Y t‖ ≤ t*B := by
    have hu := change_le_const (f := fun t => X t - Y t) ht.1 (C := B)
      (fun s hst => ⟨_,(hx s ⟨hst.1,hst.2.trans ht.2⟩).fun_sub
        (h.pos s hst.1),hv s ⟨hst.1,hst.2.trans ht.2⟩⟩)
    simpa [hz,mul_comm] using hu
  have hl (t) (ht : t ∈ Icc 0 b) : (‖Y 0‖ + t*‖U 0‖)/4 ≤ ‖X t‖ := by
    have h' := norm_sub_norm_le (Y t) (X t)
    rw [norm_sub_rev] at h'
    linarith [hd t ht,h.lower hα le_rfl ht.1,mul_le_mul_of_nonneg_left hs ht.1]
  refine ⟨hl,inverse_cost hr hw (by norm_num) hb ?_,?_⟩
  · intro t ht
    have := ht.1
    have hpos : 0 < ‖Y 0‖ + t*‖U 0‖ := by positivity
    rw [grav_norm,hα,one_mul,one_add_one_eq_two,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    calc
      _ ≤ (((‖Y 0‖+t*‖U 0‖)/4)^2)⁻¹ := by have := hl t ht; gcongr
      _ = _ := by field_simp; ring
  rw [show 20480*B/(‖U 0‖^2*‖Y 0‖) = (20480*B/‖U 0‖)/(‖U 0‖*‖Y 0‖) by ring]
  apply inverse_cost hr hw (by positivity) hb
  intro t ht
  have := ht.1
  have hpos : 0 < ‖Y 0‖ + t*‖U 0‖ := by positivity
  refine (grav_diff hα (by positivity) (hl t ht) (by linarith [h.lower hα le_rfl ht.1])).trans ?_
  refine (mul_le_mul_of_nonneg_left (hd t ht) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hr.le hB]

lemma tail_cost (h : Escape M Y U) (hα : α = 1) (hp : Tendsto U atTop (𝓝 P))
    (hb : 0 ≤ b) :
    Cost b (fun t => P - U t)
      (4*M/‖U 0‖^2 * (Real.log (‖Y 0‖ + b*‖U 0‖) - Real.log ‖Y 0‖)) := by
  obtain ⟨p,hp',h'⟩ := h.limit hα
  rw [tendsto_nhds_unique hp hp']
  exact ⟨fun t => ‖p-U t‖,fun t ht => (continuousAt_const.sub (h.vel t ht.1).continuousAt).norm.continuousWithinAt,
    fun _ _ => le_rfl,h.integrated h' hb⟩

lemma tail_position (h : Escape M Y U) (hb : 0 ≤ b)
    (hc : Cost b (fun t => P - U t) B) : ‖Y 0 + b • P - Y b‖ ≤ B := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => r • P) P t := by
    simpa using (hasDerivAt_id' t).smul_const P
  simpa using hc.change (g := fun t => Y 0 + t • P - Y t) hb
    (fun t ht => ((hd t).const_add _).fun_sub (h.pos t ht.1))

end Escape
end SixSeven.Flight
