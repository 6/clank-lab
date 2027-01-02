import Flight.LaunchSpin
import Flight.Band

/-! # Short continuation of the exterior bounds

First control separation alone by a strict improvement. The acceleration
bound then controls all exterior velocities, with no cap on internal speed. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {H R Q V B a b r Δ : ℝ}

structure Runway (B V Q R H r Δ : ℝ) : Prop where
  threshold : FastThreshold d hm B
  positive : 0 < V
  high : H ≤ hardCoeff d hm * V^2
  gap : B/V^2 ≤ Q/2
  small : d.upper hm * (2*r) ≤ Q/2
  speed : 0 < R
  drift : 2*Δ*(2*R) < Q
  impulse : Δ*(4*(∑ i, m i)/Q^2) ≤ R
  long : travelCost d hm * r / V < Δ
  start : d.lower hm * (B/V^2) ≤ r
  sign : takeoff d hm B/V^2 ≤ r

variable {d hm}

omit [Setting] in
lemma Runway.sep_pos (h : Runway d hm B V Q R H r Δ) : 0 < Q := by
  have h₀ := h.threshold.pos
  have h₁ := h.positive
  linarith [h.gap,show 0 < B/V^2 by positivity]

lemma Runway.exterior (h : Runway d hm B V Q R H r Δ) (hα : α = 1)
    (hab : a ≤ b) (ht : b-a ≤ Δ) (hr : Regular m q u (Icc a b))
    (ha : 2*Q ≤ separation d hm (q a)) (hu : d.OuterBound hm (u a) R)
    (hs : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*r)
    (he : ∀ t ∈ Icc a b, |totalEnergy m (q t) (u t)| ≤ H) :
    FastRegion d hm B V Q (2*R) H q u (Icc a b) := by
  have hx (t) (ht : t ∈ Icc a b) (i) (hi : ¬d.Outside i) :
      ‖q t i - d.cm hm (q t)‖ ≤ Q/2 :=
    (d.member_le hm hi _).trans ((mul_le_mul_of_nonneg_left
      (hs t ht) (upper_pos hm d).le).trans h.small)
  have hv (x) (hx' : x ∈ Icc a b) (hsep : ∀ t ∈ Icc a x, Q ≤ separation d hm (q t)) :
      d.OuterBound hm (u x) (2*R) := by
    rw [outer_iff]
    intro i
    have hi : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx'.2
    have hd := change_le_const (f := fun t => d.collapse hm (u t) i)
      (C := 4*(∑ k, m k)/Q^2) hx'.1 (fun t h' =>
        ⟨_,collapse_deriv d hm (u := fun t => force m (q t)) (hr.velocity t (hi h')) i,
          collapsed_accel d hm hα h.sep_pos ((le_separation d hm).mp (hsep t h')).2
            (hx t (hi h')) i⟩)
    have hm₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
    have hQ := h.sep_pos
    have hd' := hd.trans ((mul_le_mul_of_nonneg_right
      (show x-a ≤ Δ by linarith [hx'.2]) (by positivity)).trans h.impulse)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hd' ((outer_iff d hm).mp hu i)).trans_eq
      (two_mul R).symm)
  have hq : ContinuousOn q (Icc a b) :=
    fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
  have hQ := h.sep_pos
  have hR := h.speed
  have hc := ((continuous_separation d hm).comp_continuousOn hq).sub
    (continuousOn_const (c := Q))
  have hh := positive_from_left hab hc (sub_pos.mpr (by simp only [Function.comp_apply]; linarith))
    (by
      intro x hx' h'
      have hi : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx'.2
      have hd := separation_drop d hm hx'.1 (hr.mono hi) (R := 2*R) (fun t ht =>
        hv t (hi ht) fun y hy => sub_nonneg.mp (h' y (Icc_subset_Icc_right ht.2 hy))) (by positivity)
      have hdt := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show x-a ≤ Δ by linarith [hx'.2]) (by norm_num : (0:ℝ) ≤ 2))
        (by positivity)).trans_lt h.drift
      apply sub_pos.mpr
      simp only [Function.comp_apply]
      linarith [(abs_le.mp hd).1])
  have hh' (t) (ht : t ∈ Icc a b) : Q ≤ separation d hm (q t) :=
    (sub_pos.mp (hh t ht)).le
  exact ⟨h.threshold,h.positive,h.high,h.gap,hr,
    fun t ht => ((le_separation d hm).mp (hh' t ht)).2,hx,
    fun t ht => hv t ht fun _ hy => hh' _ (Icc_subset_Icc_right ht.2 hy),he⟩

end SixSeven.Flight
