import Flight.Momentum

/-! # A fast point lies close to one endpoint

This bound is pointwise and applies even if the visit is cut short.
It does not require an outward sign for the full triple radius. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {d : Triple n} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config (Fin n)} {H R Q V B a b t r : ℝ}

lemma fast_above (hU : d.upper hm * (d.lower hm*(B/V^2)) < ‖d.y hm (q t)‖)
    (hx : ‖d.y hm (q t)‖ ≤ ‖d.y hm (q b)‖) :
    d.lower hm * (B/V^2) < d.S hm (q b) :=
  lt_of_mul_lt_mul_left ((hU.trans_le hx).trans_le
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (d.xy_le hm _))) (upper_pos hm d).le

lemma FastRegion.endpoint_time (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (ht : t ∈ Icc a b) (hs : ∀ x ∈ Icc a b, d.S hm (q x) ≤ 2*r)
    (hc : d.Closest (q t)) (hp : ‖d.p hm (u t)‖ = V)
    (hU : d.upper hm * (d.lower hm*(B/V^2)) < ‖d.y hm (q t)‖) :
    (b-t)*V ≤ travelCost d hm*r ∨ (t-a)*V ≤ travelCost d hm*r := by
  have hV := h.positive
  have hμ := (d.my hm).μ_pos
  have hp' : ‖d.p hm (u t)‖ ∈ Icc V (2*V) := by rw [hp]; exact ⟨le_rfl,by linarith⟩
  have hy (x) (hx : x ∈ Icc a b) : ‖d.y hm (q x)‖ ≤ d.upper hm*(2*r) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((d.xy_le hm _).trans
      (mul_le_mul_of_nonneg_left (hs _ hx) (upper_pos hm d).le))
  have hf := (S_continuous hm h.regular d).sub (continuousOn_const (c := d.lower hm*(B/V^2)))
  have h₀ := sub_pos.mpr (fast_above hU (le_refl _))
  rcases le_total 0 ⟪d.y hm (q t),d.y hm (u t)⟫ with hd|hd
  · left
    have hi : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have hu := positive_from_left ht.2 (hf.mono hi) h₀ (by
      intro x hx hh
      have hg := h.mono (Icc_subset_Icc ht.1 hx.2)
      have hr := fun y he => sub_nonneg.mp (hh y he)
      exact sub_pos.mpr (fast_above hU (((hg.arc hα hr (hg.persist hα hx.1 hr
        (.inl rfl) hc hp')).forward hx.1 hd).1)))
    have hr := fun y he => sub_nonneg.mp (hu y he).le
    have hl' := (h.mono hi).arc hα hr ((h.mono hi).persist hα ht.2 hr (.inl rfl) hc hp')
    have he := hl'.duration ht.2 (hy t ht) (hy b (right_mem_Icc.mpr (ht.1.trans ht.2)))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at he
    unfold travelCost
    linarith
  right
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu := positive_from_right ht.1 (hf.mono hi) h₀ (by
    intro x hx hh
    have hg := h.mono (Icc_subset_Icc hx.1 ht.2)
    have hr := fun y he => sub_nonneg.mp (hh y he)
    exact sub_pos.mpr (fast_above hU (((hg.arc hα hr (hg.persist hα hx.2 hr
      (.inr rfl) hc hp')).backward hx.2 hd).1)))
  have hr := fun y he => sub_nonneg.mp (hu y he).le
  have hl' := (h.mono hi).arc hα hr ((h.mono hi).persist hα ht.1 hr (.inr rfl) hc hp')
  have he := hl'.duration ht.1 (hy a (left_mem_Icc.mpr (ht.1.trans ht.2))) (hy t ht)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at he
  unfold travelCost
  linarith

end SixSeven.Flight
