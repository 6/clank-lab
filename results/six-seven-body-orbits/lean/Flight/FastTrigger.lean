import Flight.FastTime
import Flight.Caps

/-! # From a pointwise fast test to the endpoint estimate

The trigger is expressed directly as S times the squared third momentum.
Its threshold is independent of scale and can be chosen for all labels. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {d w : Triple n} {q u : ℝ → Config (Fin n)} {H R J a b t v : ℝ}

def FastTimes (H D E v : ℝ) : Prop :=
  ∀ (d : Triple n) (R J a b t : ℝ) (q u : ℝ → Config (Fin n)),
    Regular m q u (Icc a b) → WithinCaps d hm v R J q u (Icc a b) →
    (∀ x ∈ Icc a b, |totalEnergy m (q x) (u x)| ≤ H) → t ∈ Icc a b →
    ∀ w, d.Same w → w.Closest (q t) → D < d.S hm (q t)*‖w.p hm (u t)‖^2 →
    (b-t)*‖w.p hm (u t)‖ ≤ E*s n v ∨ (t-a)*‖w.p hm (u t)‖ ≤ E*s n v

theorem fast_times (hα : α = 1) (H : ℝ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ v in atTop, FastTimes hm H D E v := by
  choose B hB using fun d : Triple n => threshold_exists d hm
  have hd : ∀ᶠ D : ℝ in atTop, ∀ w : Triple n, 4*B w ≤ D ∧
      w.lower hm * B w ≤ D ∧ 2*H / hardCoeff w hm ≤ D ∧
      w.upper hm * (w.lower hm)^2 * B w ≤ D := by
    refine eventually_all.mpr fun w => ?_
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨D,hD,hd⟩ := ((eventually_gt_atTop 0).and hd).exists
  have he : ∀ᶠ E : ℝ in atTop, ∀ w : Triple n, travelCost w hm ≤ E :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨E,hE,he⟩ := ((eventually_gt_atTop 0).and he).exists
  have hi : ∀ᶠ v in atTop, ∀ w : Triple n, w.upper hm * (2*s n v) ≤ qScale n v/2 := by
    refine eventually_all.mpr fun w => ?_
    filter_upwards [eventually_power (neg_lt_neg (gamma_lt_a n)) (4*w.upper hm)] with v h
    unfold s qScale
    linarith
  refine ⟨D,E,hD,hE,?_⟩
  filter_upwards [hi,eventually_ge_atTop 1,eventually_power (neg_lt_neg (gamma_lt_a n)) 1]
    with v hi hv hs
  intro d R J a b t q u hr hc hen ht w hw hcl hfast
  rw [hw.S_eq hm] at hfast
  have hr' (x) (hx : x ∈ Icc a b) : w.S hm (q x) ≤ 2*s n v := by
    rw [← hw.S_eq hm]; exact hc.radius x hx
  let V := ‖w.p hm (u t)‖
  have hV : 0 < V := by
    refine (norm_nonneg _).lt_of_ne ?_
    intro h
    rw [← h] at hfast
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hfast
    exact hfast.not_ge hD.le
  have hs' : s n v ≤ qScale n v := by simpa only [one_mul,s,qScale] using hs
  have hsize := hr' t ht
  have hq := qScale_le_one n hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd w
  have hV' : D < 2*s n v * V^2 := hfast.trans_le (mul_le_mul_of_nonneg_right hsize (sq_nonneg _))
  have hl : w.lower hm*(B w/V^2) ≤ w.S hm (q t) := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact h₂.trans hfast.le
  have hf : FastRegion w hm (B w) V (qScale n v) R H q u (Icc a b) := by
    refine ⟨hB w,hV,?_,?_,hr,fun x hx => hw.separated hm (hc.sep x hx),?_,
      fun x hx => same_outer hm hw (hc.speed x hx),hen⟩
    · have hk := hard_pos w hm
      have h₅ : D ≤ 2*V^2 := hV'.le.trans (by linarith [mul_le_mul_of_nonneg_right (hs'.trans hq) (sq_nonneg V)])
      linarith [(div_le_iff₀ hk).mp (h₃.trans h₅)]
    · rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg V)]
    exact fun x hx i h => (w.member_le hm h _).trans ((mul_le_mul_of_nonneg_left (hr' _ hx)
      (upper_pos hm w).le).trans (hi w))
  have hb : FastBand w hm V (q t) (u t) :=
    ⟨hcl,half_le_self hV.le,show V ≤ 3*V by linarith⟩
  have hy : w.upper hm * (w.lower hm * (B w/V^2)) < ‖w.y hm (q t)‖ := by
    apply lt_of_mul_lt_mul_left _ (w.lower_pos hm).le
    refine lt_of_lt_of_le ?_ (hf.size hα ht hl hb)
    rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact lt_of_eq_of_lt (by ring) (h₄.trans_lt hfast)
  have hs₀ : 0 < s n v := Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  have hh := mul_le_mul_of_nonneg_right (he w) hs₀.le
  exact (hf.endpoint_time hα ht hr' hcl rfl hy).imp (fun h => h.trans hh) (fun h => h.trans hh)

end SixSeven.Flight
