import Flight.Endpoint
import Flight.Excursion

/-! # One endpoint exception, independent of the scale and of exterior bounds -/

noncomputable section
namespace SixSeven.Flight
open NBody MeasureTheory Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {t L T R J v : ℝ}

def endpointException (T : ℝ) : Set (FullPhase (Fin n)) :=
  ⋃ j : ℕ, shrinkingTails hm T j j (1/((j:ℝ)+1)) (1/((j:ℝ)+1))

theorem endpoint_null (hα : α = 1) (T : ℝ) : volume (endpointException hm T) = 0 :=
  measure_iUnion_null fun j =>
    shrinkingTails_null hm hα T (Nat.cast_nonneg j) (Nat.cast_nonneg j) (by positivity) (by positivity)

theorem radius_floor (hv : 1 ≤ v) (hR : 0 ≤ R)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hL : L ≤ T) (hr : Regular m q u (Ico 0 L))
    (hz : (q 0,u 0) ∉ endpointException hm T) (ht : t ∈ Ico 0 L)
    (hc : WithinCaps d hm v R J q u (Ico t L)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ Ico t L, σ ≤ d.S hm (q x) := by
  have hQ : 0 < qScale n v := Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  have hS : 0 < d.S hm (q t) := Real.sqrt_pos.mpr (sq_pos d hm (hr.free t ht))
  obtain ⟨j,hj⟩ := exists_nat_gt (max (max (1/qScale n v) (1/d.S hm (q t)))
    (max |totalEnergy m (q 0) (u 0)| (max R (T*R+‖d.cm hm (q t)‖+‖q t‖))))
  simp only [max_lt_iff] at hj
  have hj' : 0 < (j:ℝ)+1 := by positivity
  have hQ' : 1/((j:ℝ)+1) ≤ qScale n v :=
    (div_le_comm₀ hj' hQ).mpr (by linarith [hj.1.1])
  have hS' : 1/((j:ℝ)+1) ≤ d.S hm (q t) :=
    (div_le_comm₀ hj' hS).mpr (by linarith [hj.1.2])
  by_contra! h
  apply hz
  refine mem_iUnion.mpr ⟨j,d,q,u,t,L,ht,hL,rfl,hr,?_,hS',h⟩
  have hs (x) (hx : x ∈ Ico t L) : Regular m q u (Icc 0 x) :=
    hr.mono (Icc_subset_Ico_right hx.2)
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rw [outer_iff]
    intro i
    have hsub : Icc t x ⊆ Ico t L := Icc_subset_Ico_right hx.2
    have hd := outer_displacement d hm hx.1 ((hs x hx).mono (Icc_subset_Icc_left ht.1))
      (fun y hy => hc.speed y (hsub hy)) i
    have ht' : ‖d.collapse hm (q t) i‖ ≤ ‖d.cm hm (q t)‖ + ‖q t‖ := by
      unfold Triple.collapse
      split
      · exact le_add_of_nonneg_right (norm_nonneg _)
      exact (norm_le_pi_norm (q t) i).trans (le_add_of_nonneg_left (norm_nonneg _))
    have hxt := mul_le_mul_of_nonneg_right (show x-t ≤ T by linarith [ht.1,hx.2]) hR
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (hd.trans hxt) ht').trans
      (by linarith only [hj.2.2.2]))
  · intro x hx
    rw [outer_iff]
    exact fun i => ((outer_iff d hm).mp (hc.speed x hx) i).trans hj.2.2.1.le
  · intro x hx
    rw [(hs x hx).conserve_energy (right_mem_Icc.mpr (ht.1.trans hx.1))]
    exact hj.2.1.le
  · intro x hx
    exact ⟨_,hQ',hc.sep x hx,half_separated d hm he (hc.radius x hx) le_rfl⟩

end SixSeven.Flight
