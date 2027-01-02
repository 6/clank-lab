import Flight.Isolation
import Common.Pretest

/-! # Ordinary incoming leg

Take the last outer crossing before first contact with the deep threshold.
The displacement estimate controls its length even with tight pairs. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {q u : ℝ → Config (Fin n)} {l t v : ℝ}

structure Incoming (v : ℝ) (q u : ℝ → Config (Fin n)) (d : Triple n) (l t : ℝ) : Prop where
  lt : l < t
  enters : d.S hm (q l) = 2*s n v
  hits : d.S hm (q t) = h n v
  interior : ∀ x ∈ Ioo l t, d.S hm (q x) ∈ Ioo (h n v) (2*s n v)
  ordinary : regularPiece hm v q u l t
  clean : ¬energyStop hm v q u t

lemma incoming_exists {a : ℝ} (ha : a < t) (hr : Regular m q u (Icc a t))
    (ho : regularPiece hm v q u a t) (he : ¬energyStop hm v q u t)
    (hs : h n v < 2*s n v) (d : Triple n) (hd : 2*s n v ≤ d.S hm (q a))
    (ht : d.S hm (q t) = h n v) (hf : ∀ x ∈ Ico a t, h n v < d.S hm (q x)) :
    ∃ l ∈ Ico a t, Incoming hm v q u d l t := by
  have hc := S_continuous hm hr d
  let K := {x | x ∈ Icc a t ∧ d.S hm (q x) = 2*s n v}
  have hK : IsClosed K := isClosed_Icc.isClosed_eq hc continuousOn_const
  have hb : d.S hm (q t) < 2*s n v := ht.trans_lt hs
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' ha.le hc ⟨hb.le,hd⟩
  obtain ⟨l,⟨hl,hl'⟩,hmax⟩ := (isCompact_Icc.of_isClosed_subset hK
    (fun _ hx => hx.1)).exists_isGreatest ⟨x,hx,hx'⟩
  have hlt : l < t := hl.2.lt_of_ne fun e => hb.ne (e ▸ hl')
  refine ⟨l,⟨hl.1,hlt⟩,hlt,hl',ht,?_,fun y hy =>
    ho y ⟨hl.1.trans hy.1,hy.2⟩,he⟩
  intro y hy
  have hay := hl.1.trans hy.1.le
  refine ⟨hf y ⟨hay,hy.2⟩,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hy.2.le
    (hc.mono (Icc_subset_Icc hay le_rfl)) ⟨hb.le,hn⟩
  exact hy.1.not_ge (hz.1.trans (hmax ⟨⟨hay.trans hz.1,hz.2⟩,hz'⟩))

lemma incoming_distance (d : Triple n) {x y : Config (Fin n)} :
    d.S hm x ≤ d.lower hm * (2 * d.upper hm * d.S hm y + 2 * ‖y-x‖) := by
  have hp := d.lower_pos hm
  refine (d.S_diameter hm x).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  have h (i j : Fin n) (hi : ¬ d.Outside i) (hj : ¬ d.Outside j) :
      ‖x i-x j‖ ≤ 2 * d.upper hm * d.S hm y + 2 * ‖y-x‖ := by
    have h₁ : ‖y i-x i‖ ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
    have h₂ : ‖y j-x j‖ ≤ ‖y-x‖ := norm_le_pi_norm (y-x) j
    rw [norm_sub_rev] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (x j),
      norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (x j),member_dist hm d hi hj y]
  unfold diameter
  exact max_le (max_le (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside]))
    (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside])))
    (h _ _ (by simp [Triple.Outside]) (by simp [Triple.Outside]))

theorem incoming_duration (hα : α = 1) {A B C : ℝ} (hp : Parameters hm A B C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, ∀ {q u : ℝ → Config (Fin n)} {l t : ℝ}
      {d : Triple n}, Regular m q u (Icc l t) → Incoming hm v q u d l t →
      (∀ x ∈ Icc l t, totalEnergy m (q x) (u x) ≤ B*v^2) →
      duration C v < t-l ∧ s n v ≤ K*v*(t-l) := by
  obtain ⟨K,hK⟩ := Finite.bddAbove_range (fun d : Triple n => 6 * d.lower hm * C)
  have he : ∀ᶠ v in atTop, ∀ d : Triple n,
      2*d.lower hm*d.upper hm*h n v ≤ s n v/2 ∧ 6*d.lower hm*len v ≤ s n v/4 := by
    refine eventually_all.mpr fun d => ?_
    have hlt : -2 + eps n < -a n := by unfold eps a; split <;> norm_num
    filter_upwards [eventually_power hlt (4*d.lower hm*d.upper hm),
      binary_small n (24*d.lower hm),eventually_gt_atTop 0] with v hh hb hv
    rw [len,hα,div_one,Real.rpow_neg hv.le,Real.rpow_two,← div_eq_mul_inv]
    constructor
    · unfold h s; linarith
    rw [div_eq_mul_inv] at hb ⊢
    linarith
  refine ⟨|K|+1,by positivity,?_⟩
  filter_upwards [he,ordinary_motion hm hα hp,eventually_gt_atTop 0] with v he hm' hv
  intro q u l t d hr hi hu
  have hs : 0 < s n v := Real.rpow_pos_of_pos hv _
  have hd := incoming_distance hm d (x := q l) (y := q t)
  rw [hi.enters,hi.hits] at hd
  obtain ⟨h₁,h₂⟩ := hm' hi.lt.le hr hi.ordinary hu
  have hp' := d.lower_pos hm
  obtain ⟨h₃,h₄⟩ := he d
  constructor
  · by_contra! hn
    linarith [mul_le_mul_of_nonneg_left (h₂ hn) hp'.le]
  have hk : 6*d.lower hm*C ≤ |K|+1 :=
    (hK (mem_range_self d)).trans (by linarith [le_abs_self K])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hv.le)
    (sub_nonneg.mpr hi.lt.le))
  linarith [mul_le_mul_of_nonneg_left h₁ hp'.le]

end SixSeven.Flight
