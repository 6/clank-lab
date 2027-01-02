import Flight.Launch
import Flight.Torque
import Flight.Isolation

/-! # Spin at the lower cutoff and on the first departing slab -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

lemma first_upper {a b r : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ r) (hb : r ≤ f b) :
    ∃ t ∈ Icc a b, f t = r ∧ ∀ x ∈ Icc a t, f x ≤ r := by
  obtain ⟨t,⟨ht,he⟩,hm⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf (continuousOn_const (c := r))) (fun _ hx => hx.1)).exists_isLeast
    (intermediate_value_Icc hab hf ⟨ha,hb⟩)
  refine ⟨t,ht,he,fun x hx => ?_⟩
  by_contra! hn
  obtain ⟨y,hy,he'⟩ := intermediate_value_Icc hx.1
    (hf.mono (Icc_subset_Icc_right (hx.2.trans ht.2))) ⟨ha,hn.le⟩
  have hty := hm ⟨⟨hy.1,hy.2.trans (hx.2.trans ht.2)⟩,he'⟩
  exact hn.ne (by rw [le_antisymm hx.2 (hty.trans hy.2),he])

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {H R Q V B a b r : ℝ}

def launchCost (B : ℝ) := 2*pairCost d hm + 6*d.upper hm*d.lower hm*B
def travelCost := 16*d.upper hm*(d.my hm).μ
def torqueCost := travelCost d hm * (5120 * (∑ i, m i) * 4)
def spinCost (B : ℝ) := launchCost d hm B + torqueCost d hm

lemma travel_pos : 0 < travelCost d hm :=
  mul_pos (mul_pos (by norm_num) (upper_pos hm d)) (d.my hm).μ_pos

variable {d hm}

lemma FastRegion.launchSpin (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hl : Launch d hm B V q u a b) (i j : Fin Setting.d) :
    |d.spin hm (q a) (u a) i j| ≤ launchCost d hm B / V := by
  have hV := h.positive
  have ha := left_mem_Icc.mpr hl.le
  have hp := (h.pair hα ha (hl.above a ha) (hl.band a ha)).2
  have hy := (le_add_of_nonneg_left (norm_nonneg _)).trans (d.xy_le hm (q a))
  rw [hl.start] at hy
  refine (abs_add_le _ _).trans ((add_le_add (minor_bound _ _ i j)
    (minor_bound _ _ i j)).trans ?_)
  have hb := mul_le_mul hy (hl.band a ha).high (norm_nonneg _) ((norm_nonneg _).trans hy)
  unfold launchCost
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  field_simp
  ring

lemma FastRegion.travel (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hl : Launch d hm B V q u a b)
    (ha : d.S hm (q a) ≤ 2*r) (hb : d.S hm (q b) ≤ 2*r) :
    b-a ≤ travelCost d hm * r / V := by
  have hy (t : ℝ) (ht : d.S hm (q t) ≤ 2*r) : ‖d.y hm (q t)‖ ≤ d.upper hm * (2*r) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((d.xy_le hm _).trans
      (mul_le_mul_of_nonneg_left ht (upper_pos hm d).le))
  have he := (h.arc hα hl.above hl.band).duration hl.le (hy a ha) (hy b hb)
  have hV := h.positive
  have hμ := (d.my hm).μ_pos
  unfold travelCost
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ hV]
  linarith

theorem FastRegion.slabSpin (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hl : Launch d hm B V q u a b)
    (hr : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*r) (hq : r ≤ Q) (i j : Fin Setting.d) :
    |d.spin hm (q b) (u b) i j| ≤ spinCost d hm B / V := by
  have hV := h.positive
  have hB := h.threshold.pos
  have hQ : 0 < Q := by linarith [h.gap,show 0 < B/V^2 by positivity]
  have hm₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
  have ht := h.travel hα hl (hr a (left_mem_Icc.mpr hl.le)) (hr b (right_mem_Icc.mpr hl.le))
  have hd := change_le_const (f := fun t => d.spin hm (q t) (u t) i j)
    (C := 5120 * (∑ k, m k) * (2*r)^2 / Q^3) hl.le (by
      intro t hx
      refine ⟨_,spin_deriv i j d hm h.regular hx,?_⟩
      rw [Real.norm_eq_abs]
      refine (torque_bound d hm hα hQ (h.sep t hx) (h.members t hx) i j).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (d.S_nonneg hm _) (hr t hx) 2) (by positivity)) (by positivity))
  rw [Real.norm_eq_abs] at hd
  have hg := (abs_sub_abs_le_abs_sub _ _).trans hd
  have hc : (b-a)*(5120 * (∑ k, m k) * (2*r)^2 / Q^3) ≤ torqueCost d hm/V := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    have h₀ := travel_pos d hm
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [d.S_nonneg hm (q b),hr b (right_mem_Icc.mpr hl.le)]) hq 3)
      hm₀
    unfold torqueCost
    field_simp
    linarith
  rw [spinCost,add_div]
  linarith [h.launchSpin hα hl i j]

end SixSeven.Flight
