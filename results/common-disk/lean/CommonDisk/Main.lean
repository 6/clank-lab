import CommonDisk.Core
import CommonDisk.Slice
open Real Set MeasureTheory

/-- Rescaling by `t0` keeps a radius of a thin ring close to the inner radius `p`. -/
lemma near {a b w ε t0 p r : ℝ} (ha0 : 0 < a) (hwa : w < a*ε) (hwb : b*w < ε) (hε : 0 < ε)
    (h1 : 1 < t0) (h2 : t0 < 1+w) (hap : a ≤ p) (hpb : p ≤ b) (hpr : p < r) (hr : r^2 < p^2+w) :
    |r/t0 - p| < ε := by
  have hp0 : 0 < p := ha0.trans_le hap
  have ht00 : 0 < t0 := one_pos.trans h1
  have hw : 0 < w := by linarith
  have k1 : r - p < ε := by
    have e1 : p*(r-p) ≤ (r-p)*(r+p) := by nlinarith [mul_pos (sub_pos.2 hpr) (hp0.trans hpr)]
    have e2 : a*ε ≤ p*ε := mul_le_mul_of_nonneg_right hap hε.le
    have e3 : p*(r-p) < p*ε := by nlinarith
    exact lt_of_mul_lt_mul_left e3 hp0.le
  have k2 : p*t0 < p + ε := by
    have e1 : p*t0 < p*(1+w) := mul_lt_mul_of_pos_left h2 hp0
    have e2 : p*w ≤ b*w := mul_le_mul_of_nonneg_right hpb hw.le
    linarith
  have k3 : ε < ε*t0 := lt_mul_of_one_lt_right hε h1
  have k4 : p < p*t0 := lt_mul_of_one_lt_right hp0 h1
  rw [abs_lt]; constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht00]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht00]; linarith

set_option maxHeartbeats 1000000 in
/-- **Main theorem.** For every `0 < α < 1/2` there are two bounded open sets in the plane such that
no open disk and no open half-plane contains exactly the fraction `α` of the area of both.
`B` is a thin ring, and `A` consists of a slightly smaller and a slightly larger thin ring. -/
theorem no_common_disk {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ Bornology.IsBounded A ∧ Bornology.IsBounded B ∧
      0 < volume A ∧ 0 < volume B ∧
      (∀ (c : ℂ) (ρ : ℝ), ¬ (volume (Metric.ball c ρ ∩ A) = ENNReal.ofReal α * volume A ∧
        volume (Metric.ball c ρ ∩ B) = ENNReal.ofReal α * volume B)) ∧
      (∀ (v : ℂ) (s : ℝ), v ≠ 0 →
        ¬ (volume ({z : ℂ | s < v.re * z.re + v.im * z.im} ∩ A) = ENNReal.ofReal α * volume A ∧
          volume ({z : ℂ | s < v.re * z.re + v.im * z.im} ∩ B) = ENNReal.ofReal α * volume B)) := by
  have hp := pi_pos
  obtain ⟨a, b, δ, ε, m, hε, hεa, haε, hbε, hδ, hδα, hm, hαm, hcore⟩ := core h0 h1
  have ha0 : 0 < a := hε.trans hεa
  have ha1 : a < 1 := by linarith
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hm0 : 0 ≤ m := (mul_nonneg (by linarith) hp.le).trans hαm
  have pa : 0 < α-δ := by linarith
  have pb : 0 < 1-α+δ := by linarith
  -- the common area is `π w`
  obtain ⟨w, hw0, hwa, hwb⟩ : ∃ w : ℝ, 0 < w ∧ w < a*ε ∧ b*w < ε := by
    refine ⟨a*ε/(b+1), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos ha0 hε]
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hb0 hε]
  have hwε : w < ε := by nlinarith
  have outer : ∀ p u : ℝ, 0 < p → 0 < u → p < √(p^2+u) ∧ (√(p^2+u))^2 = p^2+u := by
    intro p u h h'
    exact ⟨lt_sqrt_of_sq_lt (by linarith), sq_sqrt (by positivity)⟩
  obtain ⟨la, sa⟩ := outer a ((α-δ)*w) ha0 (by positivity)
  obtain ⟨lb, sb⟩ := outer b ((1-α+δ)*w) hb0 (by positivity)
  obtain ⟨l1, s1⟩ := outer 1 w one_pos hw0
  set qa := √(a^2+(α-δ)*w)
  set qb := √(b^2+(1-α+δ)*w)
  set q := √(1^2+w)
  clear_value qa qb q
  have hqa1 : qa < 1 := by nlinarith
  have hq : q < 1+w := by nlinarith
  have va : volume (ann a qa) = ENNReal.ofReal (π*((α-δ)*w)) := by
    rw [area ha0 la]; congr 2; linarith
  have vb : volume (ann b qb) = ENNReal.ofReal (π*((1-α+δ)*w)) := by
    rw [area hb0 lb]; congr 2; linarith
  have v1 : volume (ann 1 q) = ENNReal.ofReal (π*w) := by
    rw [area one_pos l1]; congr 2; linarith
  have hdisj : Disjoint (ann a qa) (ann b qb) := by
    rw [Set.disjoint_left]; rintro z ⟨-, h⟩ ⟨h', -⟩; linarith
  have vA : volume (ann a qa ∪ ann b qb) = ENNReal.ofReal (π*w) := by
    rw [measure_union hdisj (isOpen_ann b qb).measurableSet, va, vb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- one pair of circles is enough
  have finish : ∀ H : Set ℂ, MeasurableSet H →
      (∀ t0 ∈ Ioo 1 q, ang H t0 ≤ ENNReal.ofReal (2*(π*α)) → ∀ ta ∈ Ioo a qa, ∀ tb ∈ Ioo b qb,
        ENNReal.ofReal (α-δ) * ang H ta + ENNReal.ofReal (1-α+δ) * ang H tb
          ≤ ENNReal.ofReal (2*m)) →
      ¬ (volume (H ∩ (ann a qa ∪ ann b qb)) = ENNReal.ofReal α * volume (ann a qa ∪ ann b qb) ∧
        volume (H ∩ ann 1 q) = ENNReal.ofReal α * volume (ann 1 q)) := by
    rintro H hH hP ⟨hA, hB⟩
    obtain ⟨t0, ht0, hL⟩ := exists_low one_pos l1 hH
    obtain ⟨ta, hta, hLa⟩ := exists_high ha0 la hH
    obtain ⟨tb, htb, hLb⟩ := exists_high hb0 lb hH
    have hL' : ang H t0 ≤ ENNReal.ofReal (2*(π*α)) := by
      have e : (q^2-1^2)/2 = w/2 := by linarith
      rw [hB, v1, e, ← ENNReal.ofReal_mul h0.le,
        show α*(π*w) = w/2*(2*(π*α)) by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ w/2)] at hL
      exact (ENNReal.mul_le_mul_iff_right (by simpa using hw0) ENNReal.ofReal_ne_top).1 hL
    have hb := hP t0 ht0 hL' ta hta tb htb
    have ea : (qa^2-a^2)/2 = w/2*(α-δ) := by linarith
    have eb : (qb^2-b^2)/2 = w/2*(1-α+δ) := by linarith
    rw [ea, ENNReal.ofReal_mul (by positivity)] at hLa
    rw [eb, ENNReal.ofReal_mul (by positivity)] at hLb
    have : ENNReal.ofReal (α*(π*w)) ≤ ENNReal.ofReal (w/2*(2*m)) := by
      calc ENNReal.ofReal (α*(π*w)) = volume (H ∩ (ann a qa ∪ ann b qb)) := by
            rw [hA, vA, ENNReal.ofReal_mul h0.le]
        _ ≤ volume (H ∩ ann a qa) + volume (H ∩ ann b qb) := by
            rw [inter_union_distrib_left]; exact measure_union_le _ _
        _ ≤ _ := add_le_add hLa hLb
        _ = ENNReal.ofReal (w/2) *
            (ENNReal.ofReal (α-δ) * ang H ta + ENNReal.ofReal (1-α+δ) * ang H tb) := by ring
        _ ≤ ENNReal.ofReal (w/2) * ENNReal.ofReal (2*m) := by gcongr
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    nlinarith
  -- sets whose circular slices are arcs of the standard form
  have std : ∀ (H : Set ℂ) (x y : ℝ), 0 ≤ x →
      (∀ r, 0 < r → ang H r = ENNReal.ofReal (2 * arccos ((x*r^2+y)/r))) →
      ∀ t0 ∈ Ioo 1 q, ang H t0 ≤ ENNReal.ofReal (2*(π*α)) → ∀ ta ∈ Ioo a qa, ∀ tb ∈ Ioo b qb,
        ENNReal.ofReal (α-δ) * ang H ta + ENNReal.ofReal (1-α+δ) * ang H tb
          ≤ ENNReal.ofReal (2*m) := by
    intro H x y hx hs t0 ht0 hL ta hta tb htb
    have ht00 : 0 < t0 := by linarith [ht0.1]
    have hta0 : 0 < ta := ha0.trans hta.1
    have htb0 : 0 < tb := hb0.trans htb.1
    rw [hs t0 ht00, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
    have hκ : cos (π*α) ≤ x*t0 + y/t0 := by
      have e1 : (x*t0^2+y)/t0 = x*t0 + y/t0 := by field_simp
      rw [e1] at hL
      by_contra hc; push Not at hc
      have h3 : arccos (x*t0+y/t0) ≤ π*α := by linarith
      have h4 : -1 < x*t0+y/t0 := by
        by_contra h5; push Not at h5
        rw [arccos_of_le_neg_one h5] at h3; nlinarith
      have h5 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by nlinarith) h3
      rw [cos_arccos h4.le (hc.le.trans (cos_le_one _))] at h5
      linarith
    have hra : ta^2 < a^2 + w := by nlinarith [hta.2, mul_pos pb hw0]
    have hrb : tb^2 < b^2 + w := by nlinarith [htb.2, mul_pos pa hw0]
    have := hcore (ta/t0) (tb/t0) (near ha0 hwa hwb hε ht0.1 (ht0.2.trans hq) le_rfl (by linarith) hta.1 hra)
      (near ha0 hwa hwb hε ht0.1 (ht0.2.trans hq) (by linarith) le_rfl htb.1 hrb) (x*t0) (y/t0) (by positivity) hκ
    have e2 : ∀ r, 0 < r → (x*t0*(r/t0)^2 + y/t0)/(r/t0) = (x*r^2+y)/r := by
      intro r hr; field_simp
    rw [e2 ta hta0, e2 tb htb0] at this
    rw [hs ta hta0, hs tb htb0, ← ENNReal.ofReal_mul pa.le, ← ENNReal.ofReal_mul pb.le,
      ← ENNReal.ofReal_add (mul_nonneg pa.le (mul_nonneg zero_le_two (arccos_nonneg _)))
        (mul_nonneg pb.le (mul_nonneg zero_le_two (arccos_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨ann a qa ∪ ann b qb, ann 1 q, (isOpen_ann _ _).union (isOpen_ann _ _), isOpen_ann _ _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_ball (x := (0:ℂ)) (r := qa+qb)).subset ?_
    rintro z (h | h) <;> rw [mem_ball_zero_iff] <;> linarith [h.2]
  · exact (Metric.isBounded_ball (x := (0:ℂ)) (r := q)).subset fun z h =>
      mem_ball_zero_iff.2 h.2
  · rw [vA]; exact ENNReal.ofReal_pos.2 (by positivity)
  · rw [v1]; exact ENNReal.ofReal_pos.2 (by positivity)
  · intro c ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [Metric.ball_eq_empty.2 hρ]; rintro ⟨h, -⟩
      rw [empty_inter, measure_empty, vA, ← ENNReal.ofReal_mul h0.le, eq_comm,
        ENNReal.ofReal_eq_zero] at h
      have : 0 < α*(π*w) := by positivity
      linarith
    refine finish _ measurableSet_ball ?_
    by_cases hc : c = 0
    · subst hc
      intro t0 ht0 hL ta hta tb htb
      have h3 : ρ ≤ t0 := by
        by_contra h3; push Not at h3
        rw [ang_ball_zero' ρ (by linarith [ht0.1]) h3,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
        nlinarith
      have h4 : ρ ≤ tb := by linarith [ht0.2, htb.1]
      rw [ang_ball_zero ρ (hb0.trans htb.1) h4, mul_zero, add_zero]
      calc _ ≤ ENNReal.ofReal (α-δ) * ENNReal.ofReal (2*π) := by gcongr; exact ang_le _ _
        _ = ENNReal.ofReal ((α-δ)*(2*π)) := (ENNReal.ofReal_mul pa.le).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    · exact std _ (1/(2*‖c‖)) ((‖c‖^2-ρ^2)/(2*‖c‖)) (by positivity)
        (fun r hr => ang_ball hc ρ hρ hr)
  · intro v s hv
    refine finish _ (measurableSet_lt measurable_const (by fun_prop)) ?_
    exact std _ 0 (s/‖v‖) le_rfl (fun r hr => ang_half hv s hr)
