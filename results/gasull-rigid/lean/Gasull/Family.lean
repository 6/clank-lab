import Gasull.Flow

/-! Solutions which start above a periodic solution, for a range of parameters. -/

open Set Filter Topology Real Metric intervalIntegral
open scoped NNReal

namespace Gasull

/-- A function which does not decrease while negative stays nonnegative. -/
theorem nonneg_of_deriv {D D' : ℝ → ℝ} {p q : ℝ} (hD : ContinuousOn D (Icc p q)) (h0 : 0 ≤ D p)
    (hd : ∀ t ∈ Ioo p q, HasDerivAt D (D' t) t) (hg : ∀ t ∈ Ioo p q, D t < 0 → 0 ≤ D' t) :
    ∀ t ∈ Icc p q, 0 ≤ D t := by
  intro t ht
  by_contra hn
  obtain ⟨s, hs, hs0, hs1⟩ := last_nonpos (f := fun x => -D x) ht.1
    (hD.mono (Icc_subset_Icc_right ht.2)).neg (by linarith) (by linarith [not_le.1 hn])
  have m : MonotoneOn D (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hD.mono (Icc_subset_Icc hs.1 ht.2)) (fun x hx => ?_) fun x hx => ?_
    all_goals
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo p q := ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
    · exact (hd x hx').differentiableAt.differentiableWithinAt
    · rw [(hd x hx').deriv]
      exact hg x hx' (by linarith [hs1 x ⟨hx.1, hx.2.le⟩])
  have := m ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
  have := hs1 t ⟨hs.2, le_rfl⟩
  linarith

/-- The affine combination `f + μ g`. -/
def aff (f g : ℝ → ℝ) (μ t : ℝ) : ℝ := f t + μ*g t

theorem aff_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (μ : ℝ) :
    Continuous (aff f g μ) := hf.add (continuous_const.mul hg)

/-- Solutions starting above a curve `u` which every equation in the range crosses upwards. -/
theorem family_above {a0 a1 : ℝ} {M0 M1 C0 C1 u u' : ℝ → ℝ} (cM0 : Continuous M0) (cM1 : Continuous M1)
    (cC0 : Continuous C0) (cC1 : Continuous C1) {m1 m2 X : ℝ}
    (pu : ∀ t, 0 < u t) (du : ∀ t, HasDerivAt u (u' t) t) (hX : u 0 ≤ X) (hm : m1 ≤ m2)
    (hS : ∀ μ ∈ Icc m1 m2, ∀ t, u' t ≤ -(a0 + μ*a1)*u t - aff M0 M1 μ t - aff C0 C1 μ t/u t) :
    ∃ U : ℝ → ℝ → ℝ → ℝ, Continuous (fun q : (ℝ × ℝ) × ℝ => U q.1.1 q.1.2 q.2) ∧
      (∀ x μ t, 0 < U x μ t) ∧ ∀ x ∈ Icc (u 0) X, ∀ μ ∈ Icc m1 m2,
        Arc (a0 + μ*a1) (aff M0 M1 μ) (aff C0 C1 μ) (U x μ) ∧ U x μ 0 = x ∧
        ∀ t ∈ Icc 0 (2*π), u t ≤ U x μ t := by
  have h2 := two_pi_pos'
  have u0 := pu 0
  let R : ℝ≥0 := ⟨|log (u 0)| + |log X| + |m1| + |m2|, by positivity⟩
  have hR : (R:ℝ) = |log (u 0)| + |log X| + |m1| + |m2| := rfl
  have cu : Continuous (fun t => log (u t)) := (continuous_iff_continuousAt.2 fun t => (du t).continuousAt).log
    fun t => (pu t).ne'
  obtain ⟨Y, cY, hY⟩ := flow (a0 := a0) (a1 := a1) cM0 cM1 cC0 cC1 cu R
  let px := fun x => (projIcc (u 0) X hX x : ℝ)
  let pm := fun μ => (projIcc m1 m2 hm μ : ℝ)
  let pt := fun t => (projIcc 0 (2*π) h2.le t : ℝ)
  have cpx : Continuous px := continuous_subtype_val.comp continuous_projIcc
  have cpm : Continuous pm := continuous_subtype_val.comp continuous_projIcc
  have cpt : Continuous pt := continuous_subtype_val.comp continuous_projIcc
  have hpx : ∀ x, px x ∈ Icc (u 0) X := fun x => (projIcc (u 0) X hX x).2
  have hpm : ∀ x, pm x ∈ Icc m1 m2 := fun x => (projIcc m1 m2 hm x).2
  have hpt : ∀ x, pt x ∈ Icc 0 (2*π) := fun x => (projIcc 0 (2*π) h2.le x).2
  have epx : ∀ x ∈ Icc (u 0) X, px x = x := fun x hx => by simp only [px]; rw [projIcc_of_mem _ hx]
  have epm : ∀ x ∈ Icc m1 m2, pm x = x := fun x hx => by simp only [pm]; rw [projIcc_of_mem _ hx]
  have ept : ∀ x ∈ Icc 0 (2*π), pt x = x := fun x hx => by simp only [pt]; rw [projIcc_of_mem _ hx]
  have hbox : ∀ x ∈ Icc (u 0) X, ∀ μ ∈ Icc m1 m2, (log x, μ) ∈ closedBall (0:ℝ × ℝ) R := by
    intro x hx μ hμ
    have x0 := u0.trans_le hx.1
    have l1 := log_le_log u0 hx.1
    have l2 := log_le_log x0 hx.2
    have i1 := abs_le_max_abs_abs l1 l2
    have i2 := abs_le_max_abs_abs hμ.1 hμ.2
    have j1 : max |log (u 0)| |log X| ≤ |log (u 0)| + |log X| :=
      max_le (by linarith [abs_nonneg (log X)]) (by linarith [abs_nonneg (log (u 0))])
    have j2 : max |m1| |m2| ≤ |m1| + |m2| :=
      max_le (by linarith [abs_nonneg m2]) (by linarith [abs_nonneg m1])
    rw [mem_closedBall_zero_iff, Prod.norm_def, hR]
    refine max_le ?_ ?_ <;> simp only [norm_eq_abs]
    · linarith [abs_nonneg m1, abs_nonneg m2]
    · linarith [abs_nonneg (log (u 0)), abs_nonneg (log X)]
  refine ⟨fun x μ t => exp (Y ((log (px x), pm μ), pt t)), ?_, fun _ _ _ => exp_pos _,
    fun x hx μ hμ => ?_⟩
  · refine continuous_exp.comp (cY.comp_continuous ?_ fun q => ?_)
    · refine Continuous.prodMk (Continuous.prodMk (Continuous.log (by fun_prop) fun q => ?_)
        (by fun_prop)) (by fun_prop)
      exact (u0.trans_le (hpx _).1).ne'
    · exact ⟨hbox _ (hpx _) _ (hpm _), hpt _⟩
  · have hb := hbox x hx μ hμ
    obtain ⟨y0, dy⟩ := hY _ hb
    simp only [epx x hx, epm μ hμ]
    simp only at y0 dy
    have x0 := u0.trans_le hx.1
    -- the clamp is never active
    have low : ∀ t ∈ Icc 0 (2*π), 0 ≤ Y ((log x, μ), t) - log (u t) := by
      refine nonneg_of_deriv (fun t ht => ((dy t ht).continuousWithinAt).sub
        cu.continuousAt.continuousWithinAt) ?_ (fun t ht => ((dy t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).sub ((du t).log (pu t).ne')) fun t ht hneg => ?_
      · rw [y0]; linarith [log_le_log u0 hx.1]
      · have hy := pu t
        rw [lfld, max_eq_right (by linarith), exp_neg, exp_log hy]
        have h3 := hS μ hμ t
        have e : -(a0 + μ*a1) - (M0 t + μ*M1 t)*(u t)⁻¹ - (C0 t + μ*C1 t)*(u t)⁻¹^2
            - u' t/u t
            = (-(a0 + μ*a1)*u t - aff M0 M1 μ t - aff C0 C1 μ t/u t - u' t)/u t := by
          unfold aff; field_simp
        rw [e]; exact div_nonneg (by linarith) hy.le
    have cc : Continuous fun t => Y ((log x, μ), pt t) :=
      cY.comp_continuous (by fun_prop) fun t => ⟨hb, hpt t⟩
    refine ⟨⟨fun t => exp_pos _, continuous_exp.comp cc, fun t ht => ?_⟩, ?_, fun t ht => ?_⟩
    · have h3 := (dy t ht).exp
      have h4 : HasDerivWithinAt (fun t => exp (Y ((log x, μ), pt t))) _ (Icc 0 (2*π)) t :=
        h3.congr (fun s hs => by rw [ept s hs]) (by rw [ept t ht])
      refine h4.congr_deriv ?_
      rw [ept t ht, lfld, max_eq_left (by linarith [low t ht]), exp_neg]
      have := exp_pos (Y ((log x, μ), t))
      unfold aff; field_simp
    · rw [ept 0 ⟨le_rfl, h2.le⟩, y0, exp_log x0]
    · rw [ept t ht, ← exp_log (pu t)]
      exact exp_le_exp.2 (by linarith [low t ht])

theorem family {a0 a1 : ℝ} {M0 M1 C0 C1 u : ℝ → ℝ} (cM0 : Continuous M0) (cM1 : Continuous M1)
    (cC0 : Continuous C0) (cC1 : Continuous C1) {μ0 m1 m2 X : ℝ}
    (hu : Sol (a0 + μ0*a1) (aff M0 M1 μ0) (aff C0 C1 μ0) u) (hX : u 0 ≤ X) (hm : m1 ≤ m2)
    (hS : ∀ μ ∈ Icc m1 m2, ∀ t, (μ - μ0)*(a1*u t + M1 t + C1 t/u t) ≤ 0) :
    ∃ U : ℝ → ℝ → ℝ → ℝ, Continuous (fun q : (ℝ × ℝ) × ℝ => U q.1.1 q.1.2 q.2) ∧
      (∀ x μ t, 0 < U x μ t) ∧ ∀ x ∈ Icc (u 0) X, ∀ μ ∈ Icc m1 m2,
        Arc (a0 + μ*a1) (aff M0 M1 μ) (aff C0 C1 μ) (U x μ) ∧ U x μ 0 = x ∧
        ∀ t ∈ Icc 0 (2*π), u t ≤ U x μ t := by
  refine family_above cM0 cM1 cC0 cC1 hu.pos hu.du hX hm fun μ hμ t => ?_
  have e : -(a0 + μ*a1)*u t - aff M0 M1 μ t - aff C0 C1 μ t/u t
      - (-(a0 + μ0*a1)*u t - aff M0 M1 μ0 t - aff C0 C1 μ0 t/u t)
      = -((μ - μ0)*(a1*u t + M1 t + C1 t/u t)) := by unfold aff; ring
  linarith [hS μ hμ t]

/-- A solution started on a curve which it crosses upwards ends above it. -/
theorem Arc.gt_curve {a : ℝ} {M C v W W' : ℝ → ℝ} (cC : Continuous C) (hv : Arc a M C v)
    (pW : ∀ t, 0 < W t) (dW : ∀ t, HasDerivAt W (W' t) t) (h0 : v 0 = W 0) {σ : ℝ}
    (hf : ∀ t, 0 < σ*(-a*W t - M t - C t/W t - W' t)) :
    0 < σ*(v (2*π) - W (2*π)) := by
  have cW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  let g := fun x => -a + C x/(v x*W x)
  have cg : Continuous g := continuous_const.add (cC.div (hv.cont.mul cW)
    fun t => (mul_pos (hv.pos t) (pW t)).ne')
  let Z := fun t => σ*(v t - W t)*exp (-∫ x in (0:ℝ)..t, g x)
  have dZ : ∀ t ∈ Icc 0 (2*π), HasDerivWithinAt Z
      (σ*(-a*W t - M t - C t/W t - W' t)*exp (-∫ x in (0:ℝ)..t, g x)) (Icc 0 (2*π)) t := by
    intro t ht
    refine ((((hv.du t ht).sub (dW t).hasDerivWithinAt).const_mul σ).mul
      ((cg.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp.hasDerivWithinAt)).congr_deriv ?_
    have := hv.pos t; have := pW t
    simp only [g, Pi.neg_apply, Pi.sub_apply]; field_simp; ring
  have m : StrictMonoOn Z (Icc 0 (2*π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (dZ t ht).continuousWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [((dZ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact mul_pos (hf t) (exp_pos _)
  have h2 := two_pi_pos'
  have := m ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2
  simp only [Z, h0, sub_self, mul_zero, zero_mul] at this
  exact pos_of_mul_pos_left this (exp_pos _).le

/-- Raising the parameter lowers the solution, where the forcing is positive. -/
theorem Arc.mono_param {a0 a1 μ ν : ℝ} {M0 M1 C0 C1 v w : ℝ → ℝ}
    (cC0 : Continuous C0) (cC1 : Continuous C1)
    (hv : Arc (a0 + μ*a1) (aff M0 M1 μ) (aff C0 C1 μ) v)
    (hw : Arc (a0 + ν*a1) (aff M0 M1 ν) (aff C0 C1 ν) w) (h0 : v 0 = w 0) (hμ : μ < ν)
    (hf : ∀ t ∈ Ioo 0 (2*π), 0 < a1*v t + M1 t + C1 t/v t) : w (2*π) < v (2*π) := by
  let g := fun x => -(a0 + ν*a1) + aff C0 C1 ν x/(v x*w x)
  have cg : Continuous g := continuous_const.add ((aff_cont cC0 cC1 ν).div (hv.cont.mul hw.cont)
    fun t => (mul_pos (hv.pos t) (hw.pos t)).ne')
  let Z := fun t => (v t - w t)*exp (-∫ x in (0:ℝ)..t, g x)
  have dZ : ∀ t ∈ Icc 0 (2*π), HasDerivWithinAt Z
      ((ν - μ)*(a1*v t + M1 t + C1 t/v t)*exp (-∫ x in (0:ℝ)..t, g x)) (Icc 0 (2*π)) t := by
    intro t ht
    refine (((hv.du t ht).sub (hw.du t ht)).mul
      ((cg.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp.hasDerivWithinAt)).congr_deriv ?_
    have := hv.pos t; have := hw.pos t
    simp only [g, aff, Pi.neg_apply, Pi.sub_apply]; field_simp; ring
  have m : StrictMonoOn Z (Icc 0 (2*π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (dZ t ht).continuousWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [((dZ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact mul_pos (mul_pos (sub_pos.2 hμ) (hf t ht)) (exp_pos _)
  have h2 := two_pi_pos'
  have := m ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2
  simp only [Z, h0, sub_self, zero_mul] at this
  linarith [pos_of_mul_pos_left this (exp_pos _).le]

end Gasull
