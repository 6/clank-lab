import Gasull.Branches

/-! The two branches of a periodic orbit with multiplier one satisfy the paired equations. -/

open Set Real Filter Topology

namespace Gasull

theorem ratio_limit {ι : Type*} {F : Filter ι} {g1 g2 w : ι → ℝ} {L : ℝ} (hL : L ≠ 0)
    (h1 : Tendsto (fun y => g1 y^2*w y) F (𝓝 L)) (h2 : Tendsto (fun y => g2 y^2*w y) F (𝓝 L))
    (hw : ∀ᶠ y in F, w y ≠ 0) : Tendsto (fun y => |g2 y/g1 y|) F (𝓝 1) := by
  have h := (h2.div h1 hL).sqrt
  rw [div_self hL, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [hw] with y hy
  simp only [Pi.div_apply]
  rw [mul_div_mul_right _ _ hy, ← div_pow, sqrt_sq_eq_abs]

theorem comp_branch {F t : ℝ → ℝ} {s X y : ℝ} (hF : HasDerivAt F (s*X) (t y))
    (ht : HasDerivAt t s⁻¹ y) (hs : s ≠ 0) : HasDerivAt (fun y => F (t y)) X y :=
  (hF.comp y ht).congr_deriv (by field_simp)

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

omit O in
theorem lin_lower {t : ℝ} (hb : 0 < b) (hH : 0 < k/b + l) (hs : 0 < sin t) :
    b*(-quad a l t) < lin a b k t*sin t := by
  have : lin a b k t*sin t = b*(k/b + l)*sin t^2 + b*(-quad a l t) := by
    unfold lin quad; field_simp; ring
  rw [this]
  have : 0 < b*(k/b + l)*sin t^2 := by positivity
  linarith

theorem bound1 {t : ℝ} (hb : 0 < b) (hH : 0 < k/b + l) (hs : 0 < sin t) (hC : quad a l t < 0) :
    (1 - tanh (asym u t)^2)*coef a b k l u t ≤ -(2*b/(1/r + r)) := by
  have hr := O.hr
  have hB := lin_lower (a := a) hb hH hs
  have hu := O.upos t
  have hv := O.vpos t
  have hu1 := O.h1 t
  have hv1 := O.hv1 t
  rw [O.one_sub_sq, coef]
  unfold mid
  generalize lin a b k t = M at *
  generalize sin t = s at *
  generalize u t = U at *
  generalize opp u t = V at *
  obtain ⟨C, hCe⟩ : ∃ C, C = -quad a l t := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCe]; linarith
  have e : quad a l t = -C := by rw [hCe, neg_neg]
  rw [e] at hB ⊢
  rw [neg_neg] at hB
  have k1 : s*(U + V) ≤ (1/r + r)*(U*V) := by
    have a1 : s*V ≤ 1/r*(U*V) := by
      have := mul_le_mul_of_nonneg_right hu1.le hv.le
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr]; linarith
    have a2 : s*U ≤ r*(U*V) := by
      have := (div_le_iff₀ hr).1 hv1.le
      nlinarith
    linarith
  have k2 : b*C*(s*(U + V)) ≤ M*s*((1/r + r)*(U*V)) :=
    mul_le_mul hB.le k1 (by positivity) ((mul_pos hb hC0).le.trans hB.le)
  have k3 : b*C*(U + V) ≤ M*((1/r + r)*(U*V)) := by
    refine le_of_mul_le_mul_right ?_ hs
    linarith
  have k4 : U*V/((U + V)/2)^2*(M*((U + V)/2)/(-C)) = -(2*(M*(U*V))/((U + V)*C)) := by
    field_simp
  rw [k4]
  refine neg_le_neg ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bound2 {t : ℝ} (hb : 0 < b) (hH : 0 < k/b + l) (hs : 0 < sin t) (hC : quad a l t < 0) :
    1 < 2*(1/b^2)*(1 - tanh (asym u t)^2)*coef a b k l u t^2 := by
  have hB := lin_lower (a := a) hb hH hs
  have huv := O.uv_gt t
  have hw := O.wpos t
  rw [mul_assoc, O.one_sub_sq, coef]
  have e : u t*opp u t/mid u t^2*(lin a b k t*mid u t/quad a l t)^2
      = u t*opp u t*lin a b k t^2/quad a l t^2 := by
    have := hC.ne
    field_simp
  rw [e]
  have hq2' : 0 < quad a l t^2 := sq_pos_of_neg hC
  have hbC : 0 < b*(-quad a l t) := mul_pos hb (neg_pos.2 hC)
  have hM : 0 < lin a b k t := pos_of_mul_pos_left (hbC.trans hB) hs.le
  have k1 : (b*quad a l t)^2 < (lin a b k t*sin t)^2 := by nlinarith
  have k2 : lin a b k t^2*sin t^2 < lin a b k t^2*(u t*opp u t) :=
    mul_lt_mul_of_pos_left huv (by positivity)
  have k3 : b^2 < u t*opp u t*lin a b k t^2/quad a l t^2 := by
    rw [lt_div_iff₀ hq2']; nlinarith
  have k4 : 1/b^2*b^2 < 1/b^2*(u t*opp u t*lin a b k t^2/quad a l t^2) :=
    mul_lt_mul_of_pos_left k3 (by positivity)
  have k5 : 1/b^2*b^2 = 1 := by field_simp
  linarith

end Orbit

/-- A periodic orbit whose first variation `P` is periodic. -/
structure Neutral (a b k l r : ℝ) (u P : ℝ → ℝ) : Prop where
  O : Orbit a b k l r u
  p : Par a b k l
  dP : ∀ t, HasDerivAt P ((-a + quad a l t/u t^2)*P t) t
  Ppos : ∀ t, 0 < P t
  Pper : ∀ t, P (t + 2*π) = P t

/-- The new time. -/
noncomputable def clock (u P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (log (P t) + log (opp P t))/4 - log (mid u t)/2

/-- Antisymmetric part of the logarithm of the variation. -/
noncomputable def skew (P : ℝ → ℝ) (t : ℝ) : ℝ := (log (P t) - log (opp P t))/2

namespace Neutral
variable {a b k l r : ℝ} {u P : ℝ → ℝ} (N : Neutral a b k l r u P)
include N

theorem Qpos (t : ℝ) : 0 < opp P t := N.Ppos _

theorem Popp (t : ℝ) : opp P (t + π) = P t := by
  rw [opp, show t + π + π = t + 2*π by ring, N.Pper]

theorem dQ (t : ℝ) : HasDerivAt (opp P) ((-a + quad a l t/opp u t^2)*opp P t) t := by
  have h := (N.dP (t + π)).comp_add_const t π
  rw [quad_add_pi] at h
  exact h

theorem dclock (t : ℝ) : HasDerivAt (clock u P) (speed a l u t) t := by
  have hu := N.O.upos t
  have hv := N.O.vpos t
  have hw := N.O.wpos t
  have hP := N.Ppos t
  have hQ := N.Qpos t
  have h := (((N.dP t).log hP.ne').add ((N.dQ t).log hQ.ne')).div_const 4
  have h2 := h.sub (((N.O.dmid t).log hw.ne').div_const 2)
  refine h2.congr_deriv ?_
  unfold speed mid at *
  field_simp
  ring

theorem dskew (t : ℝ) : HasDerivAt (skew P)
    (speed a l u t*(2*tanh (asym u t))) t := by
  have hu := N.O.upos t
  have hv := N.O.vpos t
  have hP := N.Ppos t
  have hQ := N.Qpos t
  have h := (((N.dP t).log hP.ne').sub ((N.dQ t).log hQ.ne')).div_const 2
  refine h.congr_deriv ?_
  rw [N.O.tanh_asym]
  unfold speed mid
  field_simp
  ring

theorem clock_add_pi (t : ℝ) : clock u P (t + π) = clock u P t := by
  rw [clock, clock, N.Popp, N.O.mid_add_pi, show P (t + π) = opp P t from rfl]; ring

theorem skew_add_pi (t : ℝ) : skew P (t + π) = -skew P t := by
  rw [skew, skew, N.Popp, show P (t + π) = opp P t from rfl]; ring

/-- Near a simple zero of `C`, the clock is quadratic in `C`. -/
theorem clock_ratio {z : ℝ} (hz : quad a l z = 0)
    (hz' : 2*(l - a)*sin z*cos z - (cos z^2 - sin z^2) ≠ 0) :
    Tendsto (fun t => (clock u P t - clock u P z)/quad a l t^2) (𝓝[≠] z)
      (𝓝 (mid u z^2/(2*(u z*opp u z)^2*(2*(l - a)*sin z*cos z - (cos z^2 - sin z^2))))) := by
  let C' := fun t => 2*(l - a)*sin t*cos t - (cos t^2 - sin t^2)
  have hC' : Continuous C' := by fun_prop
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (N.O.du t).continuousAt
  have cv : Continuous (opp u) := continuous_iff_continuousAt.2 fun t => (N.O.dv t).continuousAt
  have cw : Continuous (mid u) := continuous_iff_continuousAt.2 fun t => (N.O.dmid t).continuousAt
  have e1 : ∀ᶠ t in 𝓝[≠] z, quad a l t ≠ 0 := by
    have := (hasDerivAt_quad a l z).eventually_ne (c := 0) hz'
    exact this
  have e2 : ∀ᶠ t in 𝓝[≠] z, C' t ≠ 0 :=
    (hC'.continuousAt.eventually_ne hz').filter_mono nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun t => speed a l u t) (g' := fun t => 2*quad a l t*C' t) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (N.dclock t).sub_const _
  · refine Eventually.of_forall fun t => ?_
    refine ((hasDerivAt_quad a l t).pow 2).congr_deriv ?_
    push_cast; simp only [C']; ring
  · filter_upwards [e1, e2] with t h1 h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  · have h := (N.dclock z).continuousAt.tendsto.sub_const (clock u P z)
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_quad a l z).continuousAt.pow 2).tendsto
    rw [Pi.pow_apply, hz, zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h0 := (N.O.upos z).ne'
    have h0' := (N.O.vpos z).ne'
    have hc : ContinuousAt (fun t => mid u t^2/(2*(u t*opp u t)^2*C' t)) z := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      have := N.O.upos z; have := N.O.vpos z
      exact mul_ne_zero (by positivity) hz'
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [e1, e2] with t h1 h2
    have := (N.O.upos t).ne'
    have := (N.O.vpos t).ne'
    unfold speed
    field_simp

/-- Consequently `g²` times the elapsed clock has a limit there. -/
theorem coef_clock {z : ℝ} (hz : quad a l z = 0)
    (hz' : 2*(l - a)*sin z*cos z - (cos z^2 - sin z^2) ≠ 0) :
    Tendsto (fun t => coef a b k l u t^2*(clock u P t - clock u P z)) (𝓝[≠] z)
      (𝓝 ((lin a b k z*mid u z)^2*(mid u z^2/(2*(u z*opp u z)^2
        *(2*(l - a)*sin z*cos z - (cos z^2 - sin z^2)))))) := by
  have h1 : ContinuousAt (fun t => (lin a b k t*mid u t)^2) z :=
    (((hasDerivAt_lin a b k z).continuousAt).mul (N.O.dmid z).continuousAt).pow 2
  refine ((h1.tendsto.mono_left nhdsWithin_le_nhds).mul (N.clock_ratio hz hz')).congr fun t => ?_
  unfold coef
  ring

set_option maxHeartbeats 800000 in
/-- The paired equations, with the inverse branches of the clock. -/
theorem exists_pair : ∃ (T m κ ts : ℝ) (t1 t2 : ℝ → ℝ),
    Continuous t1 ∧ Continuous t2 ∧ t1 0 = ts ∧ t2 0 = ts ∧ t1 T = 0 ∧ t2 T = π ∧
    (∀ y ∈ Ioo 0 T, clock u P (t1 y) = y + κ ∧ clock u P (t2 y) = y + κ ∧
      quad a l (t1 y) ≠ 0 ∧ quad a l (t2 y) ≠ 0 ∧
      HasDerivAt t1 (speed a l u (t1 y))⁻¹ y ∧ HasDerivAt t2 (speed a l u (t2 y))⁻¹ y) ∧
    Pair T m (1/b^2) (curS a b k l) (2*b/(1/r + r))
      (fun y => asym u (t1 y)) (fun y => asym u (t2 y))
      (fun y => coef a b k l u (t1 y)) (fun y => coef a b k l u (t2 y))
      (fun y => cur a b k l (t1 y)) (fun y => cur a b k l (t2 y)) := by
  obtain ⟨ts, tm, h0s, hsm, hmp, hqs, hlm, hds, hq1, hq2, hl1, hl2⟩ := exists_signs N.p
  have O := N.O
  have hsp : ts < π := hsm.trans hmp
  have cc : Continuous (clock u P) :=
    continuous_iff_continuousAt.2 fun t => (N.dclock t).continuousAt
  have hsp1 : ∀ t ∈ Ioo 0 ts, speed a l u t < 0 := fun t ht => by
    have := O.upos t; have := O.vpos t; have := O.wpos t
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hq1 t ht) (by positivity)) (by positivity)
  have hsp2 : ∀ t ∈ Ioo ts π, 0 < speed a l u t := fun t ht => by
    have := O.upos t; have := O.vpos t; have := O.wpos t; have := hq2 t ht
    unfold speed; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = clock u P ts := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = clock u P 0 - κ := ⟨_, rfl⟩
  have hcp : clock u P π = clock u P 0 := by have := N.clock_add_pi 0; rwa [zero_add] at this
  have m2 : StrictMonoOn (fun t => clock u P t - κ) (Icc ts π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [((N.dclock t).sub_const κ).deriv]; exact hsp2 t ht
  have m1 : StrictMonoOn (fun x => clock u P (-x) - κ) (Icc (-ts) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    have h := ((N.dclock (-t)).comp t (hasDerivAt_neg t)).sub_const κ
    have h' : deriv (fun x => clock u P (-x) - κ) t = _ := h.deriv
    rw [h']
    have := hsp1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  obtain ⟨h2, ch2, i2, o2, h2p, h2q, d2⟩ := exists_inverse hsp (by fun_prop) m2
  obtain ⟨h1, ch1, i1, o1, h1p, h1q, d1⟩ :=
    exists_inverse (neg_lt_zero.2 h0s) (by fun_prop) m1
  have e20 : clock u P ts - κ = 0 := by rw [hκ, sub_self]
  have e2T : clock u P π - κ = T := by rw [hcp, hT]
  have e10 : clock u P (- -ts) - κ = 0 := by rw [neg_neg, e20]
  have e1T : clock u P (-0) - κ = T := by rw [neg_zero, hT]
  simp only [e20, e2T] at i2 o2 h2p h2q d2
  simp only [e10, e1T] at i1 o1 h1p h1q d1
  have o1' : ∀ y ∈ Ioo 0 T, -h1 y ∈ Ioo 0 ts := fun y hy =>
    ⟨by linarith [(o1 y hy).2], by linarith [(o1 y hy).1]⟩
  have hmI : tm ∈ Icc ts π := ⟨hsm.le, hmp.le⟩
  obtain ⟨m, hm⟩ : ∃ m, m = clock u P tm - κ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm, ← e20]; exact m2 ⟨le_rfl, hsp.le⟩ hmI hsm
  have hmT : m < T := by
    rw [hm, ← e2T]; exact m2 hmI ⟨hsp.le, le_rfl⟩ hmp
  have h2m : h2 m = tm := by
    have := i2 m ⟨hm0.le, hmT.le⟩
    exact m2.injOn this.1 hmI (this.2.trans hm)
  have lt2 : ∀ y ∈ Ioo 0 m, h2 y < tm := fun y hy => by
    have := i2 y ⟨hy.1.le, (hy.2.trans hmT).le⟩
    exact (m2.lt_iff_lt this.1 hmI).1 (by rw [this.2, ← hm]; exact hy.2)
  have gt2 : ∀ y ∈ Ioo m T, tm < h2 y := fun y hy => by
    have := i2 y ⟨(hm0.trans hy.1).le, hy.2.le⟩
    exact (m2.lt_iff_lt hmI this.1).1 (by rw [this.2, ← hm]; exact hy.1)
  have c1 : ∀ y ∈ Ioo 0 T, clock u P (-h1 y) = y + κ := fun y hy => by
    linarith [(i1 y (Ioo_subset_Icc_self hy)).2]
  have c2 : ∀ y ∈ Ioo 0 T, clock u P (h2 y) = y + κ := fun y hy => by
    linarith [(i2 y (Ioo_subset_Icc_self hy)).2]
  have D1 : ∀ y ∈ Ioo 0 T, HasDerivAt (fun y => -h1 y) (speed a l u (-h1 y))⁻¹ y := by
    intro y hy
    have hne := (hsp1 _ (o1' y hy)).ne
    have h := d1 y hy (-speed a l u (-h1 y))
      ((((N.dclock (-h1 y)).comp (h1 y) (hasDerivAt_neg _)).sub_const κ).congr_deriv (by ring))
      (neg_ne_zero.2 hne)
    exact h.neg.congr_deriv (by rw [inv_neg, neg_neg])
  have D2 : ∀ y ∈ Ioo 0 T, HasDerivAt h2 (speed a l u (h2 y))⁻¹ y := fun y hy =>
    d2 y hy _ ((N.dclock _).sub_const κ) (hsp2 _ (o2 y hy)).ne'
  have M1 : ∀ y ∈ Ioo 0 T, 0 < lin a b k (-h1 y) := fun y hy =>
    hl1 _ ⟨(o1' y hy).1.le, (o1' y hy).2.trans hsm⟩
  have S1 : ∀ y ∈ Ioo 0 T, 0 < sin (-h1 y) := fun y hy =>
    sin_pos_of_pos_of_lt_pi (o1' y hy).1 ((o1' y hy).2.trans hsp)
  have S2 : ∀ y ∈ Ioo 0 T, 0 < sin (h2 y) := fun y hy =>
    sin_pos_of_pos_of_lt_pi (h0s.trans (o2 y hy).1) (o2 y hy).2
  have cA : Continuous (asym u) := continuous_iff_continuousAt.2 fun t => (O.dasym t).continuousAt
  have hT0 : 0 < T := hm0.trans hmT
  have hb := N.p.hb0
  have hr := O.hr
  refine ⟨T, m, κ, ts, fun y => -h1 y, h2, ch1.neg, ch2, by simp [h1p], h2p, by simp [h1q], h2q,
    fun y hy => ⟨c1 y hy, c2 y hy, (hq1 _ (o1' y hy)).ne, (hq2 _ (o2 y hy)).ne', D1 y hy, D2 y hy⟩,
    ?_⟩
  refine
    { hm := hm0
      hmT := hmT
      cA1 := (cA.comp ch1.neg).continuousOn
      cA2 := (cA.comp ch2).continuousOn
      start := by simp [h1p, h2p]
      stop := by
        have := O.asym_add_pi 0
        rw [zero_add] at this
        simp only [h1q, h2q, neg_zero, this]; ring
      dA1 := fun y hy => comp_branch (O.dasym_eq (hq1 _ (o1' y hy)).ne) (D1 y hy)
        (hsp1 _ (o1' y hy)).ne
      dA2 := fun y hy => comp_branch (O.dasym_eq (hq2 _ (o2 y hy)).ne') (D2 y hy)
        (hsp2 _ (o2 y hy)).ne'
      dg1 := fun y hy => comp_branch (O.dcoef (hq1 _ (o1' y hy)).ne (M1 y hy).ne') (D1 y hy)
        (hsp1 _ (o1' y hy)).ne
      dg2 := fun y hy hne => by
        refine comp_branch (O.dcoef (hq2 _ (o2 y hy)).ne' ?_) (D2 y hy) (hsp2 _ (o2 y hy)).ne'
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hl1 _ ⟨(h0s.trans (o2 y hy).1).le, lt2 y ⟨hy.1, h⟩⟩).ne'
        · exact (hl2 _ ⟨gt2 y ⟨h, hy.2⟩, (o2 y hy).2.le⟩).ne
      cg2 := by
        refine ContinuousAt.comp (f := h2) (g := coef a b k l u) ?_ ch2.continuousAt
        rw [h2m]
        exact ((hasDerivAt_lin a b k tm).continuousAt.mul (O.dmid tm).continuousAt).div
          (hasDerivAt_quad a l tm).continuousAt (hq2 tm ⟨hsm, hmp⟩).ne'
      g1neg := fun y hy => div_neg_of_pos_of_neg (mul_pos (M1 y hy) (O.wpos _)) (hq1 _ (o1' y hy))
      g2pos := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hy.1, hy.2.trans hmT⟩
        exact div_pos (mul_pos (hl1 _ ⟨(h0s.trans (o2 y hy').1).le, lt2 y hy⟩) (O.wpos _))
          (hq2 _ (o2 y hy'))
      g2m := by simp only [h2m, coef, hlm, zero_mul, zero_div]
      g2neg := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hl2 _ ⟨gt2 y hy, (o2 y hy').2.le⟩)
          (O.wpos _)) (hq2 _ (o2 y hy'))
      hKs := N.p.curS_neg
      hK0 := by positivity
      K2s := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hy.1, hy.2.trans hmT⟩
        exact N.p.cur_low (S2 y hy') (hq2 _ (o2 y hy')) (hl1 _ ⟨(h0s.trans (o2 y hy').1).le, lt2 y hy⟩)
      K1s := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hy.1, hy.2.trans hmT⟩
        exact (N.p.cur_mid (S1 y hy') (hq1 _ (o1' y hy')) (M1 y hy')).1
      K10 := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
        exact (N.p.cur_mid (S1 y hy') (hq1 _ (o1' y hy')) (M1 y hy')).2
      K20 := fun y hy => by
        have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
        exact N.p.cur_high (S2 y hy') (hq2 _ (o2 y hy')) (hl2 _ ⟨gt2 y hy, (o2 y hy').2.le⟩)
      hB := by positivity
      hBK := by
        have e : (1/r + r)^2 = b^2 + 4 := by rw [O.hb]; field_simp; ring
        rw [div_pow, e]
        have : (3/2 + 6*(1/b^2))*((2*b)^2/(b^2 + 4)) = 6 := by field_simp; ring
        rw [this]; norm_num
      b1 := fun y hy => ?_
      b2 := fun y hy => ?_
      lim0 := ?_
      limT := ?_ }
  · have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
    exact O.bound1 hb N.p.hH (S1 y hy') (hq1 _ (o1' y hy'))
  · have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
    exact O.bound2 hb N.p.hH (S1 y hy') (hq1 _ (o1' y hy'))
  · -- the ratio at the minimum of the clock
    have hF := N.coef_clock hqs hds.ne'
    have hL : ((lin a b k ts*mid u ts)^2*(mid u ts^2/(2*(u ts*opp u ts)^2
        *(2*(l - a)*sin ts*cos ts - (cos ts^2 - sin ts^2))))) ≠ 0 := by
      have := O.upos ts; have := O.vpos ts; have := O.wpos ts
      have := hl1 ts ⟨h0s.le, hsm⟩
      positivity
    have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 T := Ioo_mem_nhdsGT hT0
    have w1 : Tendsto (fun y => -h1 y) (𝓝[>] 0) (𝓝[≠] ts) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun y hy => (o1' y hy).2.ne⟩
      have := ch1.neg.tendsto 0
      rw [Pi.neg_apply, h1p, neg_neg] at this
      exact this.mono_left nhdsWithin_le_nhds
    have w2 : Tendsto h2 (𝓝[>] 0) (𝓝[≠] ts) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun y hy => (o2 y hy).1.ne'⟩
      have := ch2.tendsto 0
      rw [h2p] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l1 := (hF.comp w1).congr' (f₂ := fun y => coef a b k l u (-h1 y)^2*y) (hev.mono fun y hy => by
      simp only [Function.comp]; rw [c1 y hy, hκ, add_sub_cancel_right])
    have l2 := (hF.comp w2).congr' (f₂ := fun y => coef a b k l u (h2 y)^2*y) (hev.mono fun y hy => by
      simp only [Function.comp]; rw [c2 y hy, hκ, add_sub_cancel_right])
    have h := (ratio_limit hL l1 l2 (hev.mono fun y hy => hy.1.ne')).neg
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm0] with y hy
    have hy' : y ∈ Ioo 0 T := ⟨hy.1, hy.2.trans hmT⟩
    have g1 : coef a b k l u (-h1 y) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (M1 y hy') (O.wpos _)) (hq1 _ (o1' y hy'))
    have g2 : 0 < coef a b k l u (h2 y) :=
      div_pos (mul_pos (hl1 _ ⟨(h0s.trans (o2 y hy').1).le, lt2 y hy⟩) (O.wpos _))
        (hq2 _ (o2 y hy'))
    rw [abs_of_neg (div_neg_of_pos_of_neg g2 g1), neg_neg]
  · -- the ratio at the maximum of the clock
    have hq0 : quad a l 0 = 0 := by simp [quad]
    have hqp : quad a l π = 0 := by simp [quad]
    have hF0 := N.coef_clock hq0 (by simp)
    have hFp := N.coef_clock hqp (by simp)
    have eM : lin a b k π = -lin a b k 0 := by have := lin_add_pi a b k 0; rwa [zero_add] at this
    have eW : mid u π = mid u 0 := by have := O.mid_add_pi 0; rwa [zero_add] at this
    have eu : u π = opp u 0 := by simp [opp]
    have ev : opp u π = u 0 := by have := O.opp_opp 0; rwa [zero_add] at this
    have eL : ((lin a b k π*mid u π)^2*(mid u π^2/(2*(u π*opp u π)^2
        *(2*(l - a)*sin π*cos π - (cos π^2 - sin π^2)))))
        = ((lin a b k 0*mid u 0)^2*(mid u 0^2/(2*(u 0*opp u 0)^2
        *(2*(l - a)*sin 0*cos 0 - (cos 0^2 - sin 0^2))))) := by
      rw [eM, eW, eu, ev]
      simp only [sin_pi, cos_pi, sin_zero, cos_zero]
      ring
    rw [eL, hcp] at hFp
    have hL : ((lin a b k 0*mid u 0)^2*(mid u 0^2/(2*(u 0*opp u 0)^2
        *(2*(l - a)*sin 0*cos 0 - (cos 0^2 - sin 0^2))))) ≠ 0 := by
      have h1 := (O.upos 0).ne'; have h2 := (O.vpos 0).ne'; have h3 := (O.wpos 0).ne'
      have h4 := (hl1 0 ⟨le_rfl, h0s.trans hsm⟩).ne'
      have h5 : 2*(l - a)*sin 0*cos 0 - (cos 0^2 - sin 0^2) ≠ 0 := by simp
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero h4 h3)) (div_ne_zero (pow_ne_zero _ h3)
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (mul_ne_zero h1 h2))) h5))
    have hev : ∀ᶠ y in 𝓝[<] T, y ∈ Ioo 0 T := Ioo_mem_nhdsLT hT0
    have w1 : Tendsto (fun y => -h1 y) (𝓝[<] T) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun y hy => (o1' y hy).1.ne'⟩
      have := ch1.neg.tendsto T
      rw [Pi.neg_apply, h1q, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have w2 : Tendsto h2 (𝓝[<] T) (𝓝[≠] π) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun y hy => (o2 y hy).2.ne⟩
      have := ch2.tendsto T
      rw [h2q] at this
      exact this.mono_left nhdsWithin_le_nhds
    have eT : clock u P 0 = T + κ := by rw [hT]; ring
    have l1 := (hF0.comp w1).congr' (f₂ := fun y => coef a b k l u (-h1 y)^2*(y - T))
      (hev.mono fun y hy => by
        simp only [Function.comp]; rw [c1 y hy, eT, add_sub_add_right_eq_sub])
    have l2 := (hFp.comp w2).congr' (f₂ := fun y => coef a b k l u (h2 y)^2*(y - T))
      (hev.mono fun y hy => by
        simp only [Function.comp]; rw [c2 y hy, eT, add_sub_add_right_eq_sub])
    have h := ratio_limit hL l1 l2 (hev.mono fun y hy => (sub_neg.2 hy.2).ne)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hmT] with y hy
    have hy' : y ∈ Ioo 0 T := ⟨hm0.trans hy.1, hy.2⟩
    have g1 : coef a b k l u (-h1 y) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (M1 y hy') (O.wpos _)) (hq1 _ (o1' y hy'))
    have g2 : coef a b k l u (h2 y) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hl2 _ ⟨gt2 y hy, (o2 y hy').2.le⟩)
        (O.wpos _)) (hq2 _ (o2 y hy'))
    rw [abs_of_pos (div_pos_of_neg_of_neg g2 g1)]

end Neutral

end Gasull
