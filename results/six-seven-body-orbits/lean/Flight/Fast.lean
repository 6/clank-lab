import Flight.Projection

/-! # Convexity and impulse on a fast arc

The scalar projection here is the actual radial product. Its derivative
controls the entire inverse-square integral, even across a minimum of
the radius. No sign assumption or speed bound outside the arc is needed. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace
variable [Setting] {a b K w r B R : ℝ} {Y U A : ℝ → Space}

structure FastArc (Y U A : ℝ → Space) (K w : ℝ) (I : Set ℝ) : Prop where
  Kpos : 0 < K
  wpos : 0 < w
  pos : ∀ t ∈ I, HasDerivAt Y (U t) t
  vel : ∀ t ∈ I, HasDerivAt U (A t) t
  fast : ∀ t ∈ I, w ≤ ‖U t‖
  accel : ∀ t ∈ I, ‖A t‖ * ‖Y t‖^2 ≤ K
  large : ∀ t ∈ I, 2*K ≤ ‖Y t‖ * w^2

namespace FastArc
variable {I : Set ℝ}

lemma mono (H : FastArc Y U A K w I) {I' : Set ℝ} (h : I' ⊆ I) :
    FastArc Y U A K w I' :=
  ⟨H.Kpos,H.wpos,fun t ht => H.pos t (h ht), fun t ht => H.vel t (h ht),
   fun t ht => H.fast t (h ht), fun t ht => H.accel t (h ht), fun t ht => H.large t (h ht)⟩

lemma free (H : FastArc Y U A K w I) (t) (ht : t ∈ I) : 0 < ‖Y t‖ := by
  have := H.large t ht
  by_contra! h
  linarith [H.Kpos, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg w)]

lemma convex (H : FastArc Y U A K w I) (t) (ht : t ∈ I) :
    w^2/2 ≤ ‖U t‖^2 + ⟪Y t,A t⟫ := by
  have ha : ‖Y t‖ * ‖A t‖ ≤ w^2/2 := by
    apply le_of_mul_le_mul_left _ (H.free t ht)
    nlinarith [H.accel t ht,H.large t ht]
  linarith [(abs_le.mp ((abs_real_inner_le_norm _ _).trans ha)).1,
    pow_le_pow_left₀ H.wpos.le (H.fast t ht) 2]

lemma radial_growth (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b) :
    ⟪Y a,U a⟫ + (b-a)*(w^2/2) ≤ ⟪Y b,U b⟫ := by
  have h := nondecreasing (f := fun t => ⟪Y t,U t⟫ - t*(w^2/2)) hab (by
    intro t ht
    refine ⟨_, ((H.pos t ht).inner ℝ (H.vel t ht)).fun_sub
      ((hasDerivAt_id' t).mul_const _),?_⟩
    rw [real_inner_self_eq_norm_sq]
    linarith [H.convex t ht])
  linarith

lemma growth (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b) :
    ‖Y a‖^2 + 2*(b-a)*⟪Y a,U a⟫ + (b-a)^2*w^2/2 ≤ ‖Y b‖^2 := by
  have h := nondecreasing (f := fun t => ‖Y t‖^2 -
    ((t-a)*(2*⟪Y a,U a⟫) + (t-a)^2*(w^2/2))) hab (by
    intro t ht
    have hd := (hasDerivAt_id' t).sub_const a
    refine ⟨_,(H.pos t ht).norm_sq.fun_sub
      ((hd.mul_const _).fun_add ((hd.pow 2).mul_const _)),?_⟩
    norm_num
    nlinarith [(H.mono (Icc_subset_Icc_right ht.2)).radial_growth ht.1])
  nlinarith

lemma forward (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b)
    (hc : 0 ≤ ⟪Y a,U a⟫) :
    ‖Y a‖ ≤ ‖Y b‖ ∧ (b-a)*w ≤ 2*‖Y b‖ := by
  have he := H.growth hab
  have : ‖Y a‖^2 + (b-a)^2*w^2/2 ≤ ‖Y b‖^2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hab) hc]
  constructor
  · exact le_of_sq_le_sq (by linarith [mul_nonneg (sq_nonneg (b-a)) (sq_nonneg w)]) (norm_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ‖Y a‖]

lemma reverse (H : FastArc Y U A K w (Icc a b)) :
    FastArc (fun t => Y (-t)) (fun t => -U (-t)) (fun t => A (-t)) K w (Icc (-b) (-a)) := by
  have h (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨H.Kpos,H.wpos,?_,?_,?_,fun t ht => H.accel _ (h t ht),
    fun t ht => H.large _ (h t ht)⟩
  · intro t ht
    simpa only [neg_smul,one_smul,Function.comp_def] using
      (H.pos _ (h t ht)).scomp t (hasDerivAt_id' t).neg
  · intro t ht
    simpa only [neg_smul,one_smul,neg_neg,Function.comp_def,Pi.neg_def] using
      ((H.vel _ (h t ht)).scomp t (hasDerivAt_id' t).neg).neg
  · intro t ht
    rw [norm_neg]
    exact H.fast _ (h t ht)

lemma backward (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b)
    (hc : ⟪Y b,U b⟫ ≤ 0) :
    ‖Y b‖ ≤ ‖Y a‖ ∧ (b-a)*w ≤ 2*‖Y a‖ := by
  simpa only [neg_neg, neg_sub_neg] using H.reverse.forward (neg_le_neg hab)
    (by simpa only [neg_neg,inner_neg_right,neg_nonneg] using hc)

lemma duration (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b)
    (ha : ‖Y a‖ ≤ R) (hb : ‖Y b‖ ≤ R) : (b-a)*w ≤ 4*R := by
  have hr := (norm_nonneg _).trans ha
  by_cases hp : 0 ≤ ⟪Y a,U a⟫
  · linarith [(H.forward hab hp).2]
  by_cases hn : ⟪Y b,U b⟫ ≤ 0
  · linarith [(H.backward hab hn).2]
  have hd : ContinuousOn (fun t => ⟪Y t,U t⟫) (Icc a b) := fun t ht =>
    ((H.pos t ht).inner ℝ (H.vel t ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hd
    (show (0:ℝ) ∈ Icc ⟪Y a,U a⟫ ⟪Y b,U b⟫ from ⟨le_of_not_ge hp,le_of_not_ge hn⟩)
  linarith [((H.mono (Icc_subset_Icc_right ht.2)).backward ht.1 he.le).2,
    ((H.mono (Icc_subset_Icc_left ht.1)).forward ht.2 he.ge).2]

lemma budget (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b) (hr : 0 < r)
    (hy : ∀ t ∈ Icc a b, r ≤ ‖Y t‖) (hu : ∀ t ∈ Icc a b, ‖U t‖ ≤ B*w) :
    (∫ t in a..b, 1/‖Y t‖^2) ≤ 2*(1+B^2)*Real.pi / (r*w) := by
  have hw := H.wpos
  apply angle_budget (d := fun t => ⟪Y t,U t⟫) (D := fun t => ‖U t‖^2 + ⟪Y t,A t⟫)
    hab (by positivity) (by positivity) (fun t ht => (H.pos t ht).continuousAt.continuousWithinAt)
  · intro t ht
    simpa only [real_inner_self_eq_norm_sq, add_comm ⟪Y t,A t⟫] using (H.pos t ht).inner ℝ (H.vel t ht)
  intro t ht
  have hi := (abs_real_inner_le_norm (Y t) (U t)).trans
    (mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))
  calc
    _ ≤ (‖Y t‖*w)^2 + (‖Y t‖*(B*w))^2 := by
      rw [← sq_abs ⟪Y t,U t⟫]
      exact add_le_add (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hy t ht) hw.le) _) (pow_le_pow_left₀ (abs_nonneg _) hi _)
    _ = 2*(1+B^2)*(w^2/2)*‖Y t‖^2 := by ring
    _ ≤ _ := by gcongr; exact H.convex t ht

theorem impulse (H : FastArc Y U A K w (Icc a b)) (hab : a ≤ b) (hr : 0 < r)
    (hy : ∀ t ∈ Icc a b, r ≤ ‖Y t‖) (hu : ∀ t ∈ Icc a b, ‖U t‖ ≤ B*w) :
    ‖U b - U a‖ ≤ K * (2*(1+B^2)*Real.pi / (r*w)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.budget hab hr hy hu) H.Kpos.le)
  rw [←intervalIntegral.integral_const_mul]
  refine change_le_integral hab (continuousOn_const.mul
    (continuousOn_const.div ((show ContinuousOn Y (Icc a b) from fun t ht =>
      (H.pos t ht).continuousAt.continuousWithinAt).norm.pow 2)
    (fun t ht => pow_ne_zero _ (H.free t ht).ne'))) ?_
  intro t ht
  refine ⟨_,H.vel t ht,?_⟩
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos (H.free t ht))]
  exact H.accel t ht

end FastArc
end SixSeven.Flight
