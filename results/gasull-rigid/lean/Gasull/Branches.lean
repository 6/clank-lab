import Gasull.Slope

/-! Signs of the linear and quadratic parts on a half turn, and the order of `K`. -/

open Set Real Filter Topology

namespace Gasull

theorem exists_angle (D : ℝ) :
    ∃ θ ∈ Ioo 0 π, ∀ t, D*sin t - cos t = sin (t - θ)/sin θ := by
  have h1 := arctan_lt_pi_div_two D
  have h2 := neg_pi_div_two_lt_arctan D
  have hc : 0 < cos (arctan D) := cos_arctan_pos D
  refine ⟨π/2 - arctan D, ⟨by linarith, by linarith⟩, fun t => ?_⟩
  have h3 : sin (arctan D) = D*cos (arctan D) := by
    have := tan_arctan D
    rw [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this
    exact this
  rw [sin_sub, cos_pi_div_two_sub, sin_pi_div_two_sub, h3]
  field_simp

/-- Parameters in the case with a negative last coefficient. -/
structure Par (a b k l : ℝ) : Prop where
  hb0 : 0 < b
  hk : 0 < k
  hl : l < 0
  hH : 0 < k/b + l
  ha : -b < a*k

/-- The factor deciding the order of `K` near the second root is positive. -/
theorem factorS_pos {a d H S : ℝ} (hd : 0 < d) (hH : 0 < H) (hHd : H < d) (had : -1 < a*d)
    (hS : S < d + a) :
    0 < S^2 + 2 + (d + a - (1 + (d+a)^2)/H)^2
      + (d + a - (1 + (d+a)^2)/H - a)*(S - (d + a)) := by
  obtain ⟨e, he⟩ : ∃ e, e = d - (1 + (d+a)^2)/H := ⟨_, rfl⟩
  have e1 : d + a - (1 + (d+a)^2)/H = a + e := by rw [he]; ring
  rw [e1, add_sub_cancel_left]
  rcases le_or_gt e 0 with h | h
  · have := mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 hS.le)
    positivity
  · have h1 : (1 + (d+a)^2)/d < (1 + (d+a)^2)/H := by gcongr
    have h2 : e*d < d^2 - (1 + (d+a)^2) := by
      have h3 : (1 + (d+a)^2)/d*d = 1 + (d+a)^2 := by field_simp
      nlinarith
    nlinarith [sq_nonneg (S + e/2), sq_nonneg (a + e/2), sq_nonneg a, sq_nonneg e]

/-- Everything needed about the two parts on a half turn. -/
theorem exists_signs {a b k l : ℝ} (p : Par a b k l) : ∃ ts tm : ℝ,
    0 < ts ∧ ts < tm ∧ tm < π ∧ quad a l ts = 0 ∧ lin a b k tm = 0 ∧
    0 < 2*(l - a)*sin ts*cos ts - (cos ts^2 - sin ts^2) ∧
    (∀ t ∈ Ioo 0 ts, quad a l t < 0) ∧ (∀ t ∈ Ioo ts π, 0 < quad a l t) ∧
    (∀ t ∈ Ico 0 tm, 0 < lin a b k t) ∧ (∀ t ∈ Ioc tm π, lin a b k t < 0) := by
  have hb := p.hb0
  obtain ⟨ts, hts, hs⟩ := exists_angle (l - a)
  obtain ⟨tm, htm, hm⟩ := exists_angle (-(k + a*b)/b)
  have ss := sin_pos_of_mem_Ioo hts
  have sm := sin_pos_of_mem_Ioo htm
  have hq : ∀ t, quad a l t = sin t*(sin (t - ts)/sin ts) := fun t => by
    rw [← hs]; unfold quad; ring
  have hl : ∀ t, lin a b k t = -(b*(sin (t - tm)/sin tm)) := fun t => by
    rw [← hm]; unfold lin; field_simp; ring
  have hcs : cos ts = (l - a)*sin ts := by
    have := hs ts; rw [sub_self, sin_zero, zero_div] at this; linarith
  have hlt : ts < tm := by
    by_contra hge
    have h1 : 0 < lin a b k ts := by
      have : lin a b k ts = b*(k/b + l)*sin ts := by unfold lin; rw [hcs]; field_simp; ring
      rw [this]; have := p.hH; positivity
    rw [hl] at h1
    have h2 := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ ts - tm by linarith)
      (by linarith [hts.2, htm.1])
    have : 0 ≤ b*(sin (ts - tm)/sin tm) := by positivity
    linarith
  refine ⟨ts, tm, hts.1, hlt, htm.2, by simp [hq], by simp [hl], ?_, ?_, ?_, ?_, ?_⟩
  · have := sin_sq_add_cos_sq ts
    have h2 : 2*(l - a)*sin ts*cos ts - (cos ts^2 - sin ts^2) = 1 := by
      linear_combination (-2*cos ts)*hcs + this
    rw [h2]; exact one_pos
  · intro t ht
    rw [hq]
    refine mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hts.2))
      (div_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) ?_) ss)
    linarith [ht.1, hts.2]
  · intro t ht
    rw [hq]
    exact mul_pos (sin_pos_of_pos_of_lt_pi (hts.1.trans ht.1) ht.2)
      (div_pos (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, hts.1])) ss)
  · intro t ht
    rw [hl]
    have h1 := sin_neg_of_neg_of_neg_pi_lt (show t - tm < 0 by linarith [ht.2])
      (by linarith [ht.1, htm.2])
    have := mul_neg_of_pos_of_neg hb (div_neg_of_neg_of_pos h1 sm)
    linarith
  · intro t ht
    rw [hl]
    have h1 := sin_pos_of_pos_of_lt_pi (show 0 < t - tm by linarith [ht.1])
      (by linarith [ht.2, htm.1])
    have : 0 < b*(sin (t - tm)/sin tm) := by positivity
    linarith

/-- The value of `K` at the second root. -/
noncomputable def curS (a b k l : ℝ) : ℝ :=
  scale a b k l*cubic a (root0 a b k) (rootS a b k l) (rootS a b k l)

namespace Par
variable {a b k l : ℝ} (p : Par a b k l)
include p

theorem scale_pos : 0 < scale a b k l := by
  have := p.hb0; have := p.hH; unfold scale; positivity

theorem gap : 0 < root0 a b k - rootS a b k l := by
  have := p.hH; unfold rootS; rw [sub_sub_cancel]; positivity

theorem cur0 : scale a b k l*cubic a (root0 a b k) (rootS a b k l) (root0 a b k) = 1/b^2 := by
  have hb := p.hb0; have hH := p.hH
  have : cubic a (root0 a b k) (rootS a b k l) (root0 a b k)
      = (1 + root0 a b k^2)*((1 + root0 a b k^2)/(k/b + l)) := by unfold cubic rootS; ring
  rw [this, scale]
  have : (0:ℝ) < 1 + root0 a b k^2 := by positivity
  generalize k/b + l = H at *
  field_simp

theorem curS_neg : curS a b k l < 0 := by
  have h := p.gap
  have : cubic a (root0 a b k) (rootS a b k l) (rootS a b k l)
      = -((1 + rootS a b k l^2)*(root0 a b k - rootS a b k l)) := by unfold cubic; ring
  rw [curS, this]
  have := p.scale_pos
  have : 0 < (1 + rootS a b k l^2)*(root0 a b k - rootS a b k l) := by positivity
  nlinarith

theorem fS {S : ℝ} (hS : S < root0 a b k) :
    0 < S^2 + 2 + rootS a b k l^2 + (rootS a b k l - a)*(S - root0 a b k) := by
  have hb := p.hb0
  refine factorS_pos (div_pos p.hk hb) p.hH (by linarith [p.hl]) ?_ hS
  rw [← mul_div_assoc, lt_div_iff₀ hb]; linarith [p.ha]

theorem f0 {S : ℝ} (hS : rootS a b k l < S) :
    0 < S^2 + 2 + root0 a b k^2 + (root0 a b k - a)*(S - rootS a b k l) := by
  have : 0 < root0 a b k - a := by
    have := p.hb0; have := p.hk; unfold root0; rw [add_sub_cancel_right]; positivity
  have := mul_pos this (sub_pos.2 hS)
  positivity

/-- Branch with `C < 0 < M`: `Ks < K < 1/b²`. -/
theorem cur_mid {t : ℝ} (hs : 0 < sin t) (hC : quad a l t < 0) (hM : 0 < lin a b k t) :
    curS a b k l < cur a b k l t ∧ cur a b k l t < 1/b^2 := by
  have hb := p.hb0; have hH := p.hH
  have h0 := slope_sub_root0 hb.ne' hM.ne'
  have h1 := slope_sub_rootS (l := l) hb.ne' hM.ne' hH.ne' hs.ne'
  have g0 : slope a b k t < root0 a b k := by
    have : 0 < (1 + root0 a b k^2)*(b*sin t)/lin a b k t := by positivity
    rw [neg_mul, neg_div] at h0; linarith
  have g1 : rootS a b k l < slope a b k t := by
    have : 0 < (1 + root0 a b k^2)*(b*(-quad a l t))/(sin t*lin a b k t*(k/b + l)) := by
      have := neg_pos.2 hC; positivity
    have e : -(1 + root0 a b k^2)*(b*quad a l t) = (1 + root0 a b k^2)*(b*(-quad a l t)) := by ring
    rw [e] at h1; linarith
  rw [cur_eq hb.ne' hM.ne' hH.ne' hs.ne' hC.ne, ← p.cur0, curS]
  have c1 := cubic_subS a (root0 a b k) (rootS a b k l) (slope a b k t)
  have c0 := cubic_sub0 a (root0 a b k) (rootS a b k l) (slope a b k t)
  exact ⟨mul_lt_mul_of_pos_left (by linarith [mul_pos (sub_pos.2 g1) (p.fS g0)]) p.scale_pos,
    mul_lt_mul_of_pos_left (by linarith [mul_neg_of_neg_of_pos (sub_neg.2 g0) (p.f0 g1)])
      p.scale_pos⟩

/-- Branch with `C, M > 0`: `K < Ks`. -/
theorem cur_low {t : ℝ} (hs : 0 < sin t) (hC : 0 < quad a l t) (hM : 0 < lin a b k t) :
    cur a b k l t < curS a b k l := by
  have hb := p.hb0; have hH := p.hH
  have h1 := slope_sub_rootS (l := l) hb.ne' hM.ne' hH.ne' hs.ne'
  have g1 : slope a b k t < rootS a b k l := by
    have : 0 < (1 + root0 a b k^2)*(b*quad a l t)/(sin t*lin a b k t*(k/b + l)) := by positivity
    rw [neg_mul, neg_div] at h1; linarith
  rw [cur_eq hb.ne' hM.ne' hH.ne' hs.ne' hC.ne', curS]
  have c1 := cubic_subS a (root0 a b k) (rootS a b k l) (slope a b k t)
  exact mul_lt_mul_of_pos_left
    (by linarith [mul_neg_of_neg_of_pos (sub_neg.2 g1) (p.fS (g1.trans (by linarith [p.gap])))])
    p.scale_pos

/-- Branch with `M < 0 < C`: `1/b² < K`. -/
theorem cur_high {t : ℝ} (hs : 0 < sin t) (hC : 0 < quad a l t) (hM : lin a b k t < 0) :
    1/b^2 < cur a b k l t := by
  have hb := p.hb0; have hH := p.hH
  have h0 := slope_sub_root0 hb.ne' hM.ne
  have g0 : root0 a b k < slope a b k t := by
    have : 0 < -(1 + root0 a b k^2)*(b*sin t)/lin a b k t := by
      refine div_pos_of_neg_of_neg ?_ hM
      have : 0 < (1 + root0 a b k^2)*(b*sin t) := by positivity
      linarith
    linarith
  rw [cur_eq hb.ne' hM.ne hH.ne' hs.ne' hC.ne', ← p.cur0]
  have c0 := cubic_sub0 a (root0 a b k) (rootS a b k l) (slope a b k t)
  exact mul_lt_mul_of_pos_left
    (by linarith [mul_pos (sub_pos.2 g0) (p.f0 (S := slope a b k t) (by linarith [p.gap]))])
    p.scale_pos

end Par

/-- Inverse of a strictly increasing continuous function on an interval. -/
theorem exists_inverse {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (hf : ContinuousOn f (Icc p q))
    (hm : StrictMonoOn f (Icc p q)) : ∃ h : ℝ → ℝ, Continuous h ∧
      (∀ y ∈ Icc (f p) (f q), h y ∈ Icc p q ∧ f (h y) = y) ∧
      (∀ y ∈ Ioo (f p) (f q), h y ∈ Ioo p q) ∧ h (f p) = p ∧ h (f q) = q ∧
      ∀ y ∈ Ioo (f p) (f q), ∀ d, HasDerivAt f d (h y) → d ≠ 0 → HasDerivAt h d⁻¹ y := by
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hq : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have hfpq : f p < f q := hm hp hq hpq
  have himg : f '' Icc p q = Icc (f p) (f q) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hpq.le hf)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hm.monotoneOn hp hx hx.1, hm.monotoneOn hx hq hx.2⟩
  let e : Icc p q ≃o Icc (f p) (f q) :=
    (hm.orderIso f (Icc p q)).trans (Set.orderIsoOfEq _ _ himg)
  have he : ∀ x : Icc p q, (e x : ℝ) = f x := fun x => rfl
  let h : ℝ → ℝ := fun y => (e.symm (projIcc _ _ hfpq.le y) : ℝ)
  have hc : Continuous h := continuous_subtype_val.comp
    (e.symm.continuous.comp continuous_projIcc)
  have hinv : ∀ y ∈ Icc (f p) (f q), h y ∈ Icc p q ∧ f (h y) = y := by
    intro y hy
    refine ⟨(e.symm _).2, ?_⟩
    have := he (e.symm (projIcc _ _ hfpq.le y))
    rw [e.apply_symm_apply, projIcc_of_mem hfpq.le hy] at this
    simp only [h]
    rw [projIcc_of_mem hfpq.le hy]
    exact this.symm
  have hinj := hm.injOn
  have h0 : h (f p) = p := hinj (hinv _ ⟨le_rfl, hfpq.le⟩).1 hp (hinv _ ⟨le_rfl, hfpq.le⟩).2
  have h1 : h (f q) = q := hinj (hinv _ ⟨hfpq.le, le_rfl⟩).1 hq (hinv _ ⟨hfpq.le, le_rfl⟩).2
  have hoo : ∀ y ∈ Ioo (f p) (f q), h y ∈ Ioo p q := by
    intro y hy
    obtain ⟨a1, a2⟩ := hinv y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne a1.1 fun hh => ?_, lt_of_le_of_ne a1.2 fun hh => ?_⟩
    · rw [← hh] at a2; exact hy.1.ne a2
    · rw [hh] at a2; exact hy.2.ne a2.symm
  refine ⟨h, hc, hinv, hoo, h0, h1, fun y hy d hd hd0 => ?_⟩
  refine HasDerivAt.of_local_left_inverse hc.continuousAt hd hd0 ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact (hinv z (Ioo_subset_Icc_self hz)).2

end Gasull
