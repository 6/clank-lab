import Hurwitz.Weak

/-! Localized test sections, the curl identity, and the holomorphic solution. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

/-- A disc on which the bundle is trivial. -/
def Good (D : JumpData V) (q : ℂ) (r : ℝ) : Prop :=
  ∀ x : ℝ, (x : ℂ) ∈ ball q r → x ∉ D.P ∧ q.im = 0 ∧ D.J x = D.J q.re

lemma exists_good {q : ℂ} (hq : ∀ p ∈ D.P, q ≠ (p : ℂ)) : ∃ r, 0 < r ∧ Good D q r := by
  by_cases h : q.im = 0
  · have hq' : q = (q.re : ℂ) := by apply Complex.ext <;> simp [h]
    have h1 : q.re ∉ D.P := fun hp => hq _ hp hq'
    have h1' : ∀ᶠ x in 𝓝 q.re, x ∉ D.P := D.P.finite_toSet.isClosed.isOpen_compl.mem_nhds h1
    have h2 : ∀ᶠ x in 𝓝 q.re, x ∉ D.P ∧ D.J x = D.J q.re := h1'.and (D.loc _ h1)
    obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r, hr, fun x hx => ?_⟩
    have h3 : dist x q.re < r := by
      rw [mem_ball, hq', dist_eq_norm, ← ofReal_sub, Complex.norm_real] at hx
      simpa [Real.dist_eq] using hx
    exact ⟨(hr2 h3).1, h, (hr2 h3).2⟩
  · refine ⟨|q.im|, abs_pos.2 h, fun x hx => ?_⟩
    exfalso
    rw [mem_ball, dist_eq_norm] at hx
    have := (Complex.abs_im_le_norm ((x : ℂ) - q)).trans_lt hx
    simp at this

/-- Inverse of `tw`. -/
noncomputable def untw (D : JumpData V) (q : ℂ) (f : ℂ → V) : ℂ → V := fun z =>
  if q.im = 0 ∧ z.im < 0 then D.J q.re (f z) else f z

lemma inner_untw (q z : ℂ) (u f : ℂ → V) :
    ⟪u z, untw D q f z⟫_ℂ = ⟪tw D q u z, f z⟫_ℂ := by
  unfold untw tw
  split_ifs with h
  · rw [← (D.J q.re).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  · rfl

lemma untw_mem {q : ℂ} {r : ℝ} (hg : Good D q r) {f : ℂ → V} (hf : ContDiff ℝ 2 f)
    (hs : tsupport f ⊆ ball q r) : untw D q f ∈ Sec D := by
  have hz : ∀ z, f z = 0 → untw D q f z = 0 := by
    intro z h; unfold untw; split_ifs <;> simp [h]
  have hcs : HasCompactSupport f :=
    (isCompact_closedBall q r).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans ball_subset_closedBall)
  refine ⟨hcs.mono fun z h => fun h0 => h (hz z h0), fun p hp => ?_, fun w => ?_⟩
  · have hp' : (p : ℂ) ∉ tsupport f := fun h => (hg p (hs h)).1 hp
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp'] with z h
    exact hz z h
  · by_cases hw : w ∈ tsupport f
    · by_cases hi : w.im = 0
      · have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
        obtain ⟨-, h1, h2⟩ := hg w.re (by rw [← hw']; exact hs hw)
        have : tw D w (untw D q f) = f := by
          funext z
          by_cases h3 : z.im < 0 <;> simp [tw, untw, hi, h1, h3, h2]
        rw [this]; exact hf.contDiffAt
      · rw [tw_nonreal D hi]
        rcases lt_or_gt_of_ne hi with h | h
        · by_cases h1 : q.im = 0
          · let e : V ≃L[ℝ] V := (D.J q.re).toContinuousLinearEquiv.restrictScalars ℝ
            have h2 : untw D q f =ᶠ[𝓝 w] fun z => e (f z) := by
              filter_upwards [im_neg_nhds h] with z hz1
              simp only [untw, h1, hz1, and_self, ite_true]; rfl
            exact (e.contDiff.contDiffAt.comp w hf.contDiffAt).congr_of_eventuallyEq h2
          · have h2 : untw D q f = f := by funext z; simp [untw, h1]
            rw [h2]; exact hf.contDiffAt
        · have h2 : untw D q f =ᶠ[𝓝 w] f := by
            filter_upwards [im_pos_nhds h] with z hz1; simp [untw, not_lt.2 hz1.le]
          exact hf.contDiffAt.congr_of_eventuallyEq h2
    · have h1 : tw D w (untw D q f) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with z h
        simp [tw, hz z h]
      exact contDiffAt_const.congr_of_eventuallyEq h1

/-- Derivatives commute with (un)twisting off the axis. -/
lemma fderiv_untw (q : ℂ) {z : ℂ} (hz : z.im ≠ 0) (f : ℂ → V) (v : ℂ) :
    fderiv ℝ (untw D q f) z v = untw D q (fun w => fderiv ℝ f w v) z := by
  by_cases h : q.im = 0 ∧ z.im < 0
  · let e : V ≃L[ℝ] V := (D.J q.re).toContinuousLinearEquiv.restrictScalars ℝ
    have h1 : untw D q f =ᶠ[𝓝 z] e ∘ f := by
      filter_upwards [im_neg_nhds h.2] with w hw
      simp only [untw, h.1, hw, and_self, ite_true]; rfl
    rw [h1.fderiv_eq, e.comp_fderiv]
    simp only [untw, h, and_self, ite_true]; rfl
  · have h1 : untw D q f =ᶠ[𝓝 z] f := by
      by_cases hq : q.im = 0
      · have : 0 < z.im := lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨hq, h2⟩) (Ne.symm hz)
        filter_upwards [im_pos_nhds this] with w hw; simp [untw, not_lt.2 hw.le]
      · exact Eventually.of_forall fun w => by simp [untw, hq]
    rw [h1.fderiv_eq]; simp [untw, h]

lemma fderiv_tw (q : ℂ) {z : ℂ} (hz : z.im ≠ 0) (f : ℂ → V) (v : ℂ) :
    fderiv ℝ (tw D q f) z v = tw D q (fun w => fderiv ℝ f w v) z := by
  by_cases h : q.im = 0 ∧ z.im < 0
  · let e : V ≃L[ℝ] V := (D.J q.re).symm.toContinuousLinearEquiv.restrictScalars ℝ
    have h1 : tw D q f =ᶠ[𝓝 z] e ∘ f := by
      filter_upwards [im_neg_nhds h.2] with w hw
      simp only [tw, h.1, hw, and_self, ite_true]; rfl
    rw [h1.fderiv_eq, e.comp_fderiv]
    simp only [tw, h, and_self, ite_true]; rfl
  · have h1 : tw D q f =ᶠ[𝓝 z] f := by
      by_cases hq : q.im = 0
      · have : 0 < z.im := lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨hq, h2⟩) (Ne.symm hz)
        filter_upwards [im_pos_nhds this] with w hw; simp [tw, not_lt.2 hw.le]
      · exact Eventually.of_forall fun w => by simp [tw, hq]
    rw [h1.fderiv_eq]; simp [tw, h]

/-- Near a good point `tw` at a nearby point agrees with `tw` at the centre. -/
lemma tw_contDiffAt {q : ℂ} {r : ℝ} (hg : Good D q r) {f : ℂ → V} {k : ℕ∞ω}
    (hf : ∀ w ∈ ball q r, ContDiffAt ℝ k (tw D w f) w) {w : ℂ} (hw : w ∈ ball q r) :
    ContDiffAt ℝ k (tw D q f) w := by
  by_cases hi : w.im = 0
  · have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
    obtain ⟨-, h1, h2⟩ := hg w.re (by rw [← hw']; exact hw)
    have : tw D q f = tw D w f := by funext z; simp [tw, hi, h1, h2]
    rw [this]; exact hf w hw
  · have h0 := hf w hw
    rw [tw_nonreal D hi] at h0
    by_cases h : q.im = 0 ∧ w.im < 0
    · let e : V ≃L[ℝ] V := (D.J q.re).symm.toContinuousLinearEquiv.restrictScalars ℝ
      have h1 : tw D q f =ᶠ[𝓝 w] fun z => e (f z) := by
        filter_upwards [im_neg_nhds h.2] with z hz
        simp only [tw, h.1, hz, and_self, ite_true]; rfl
      exact (e.contDiff.contDiffAt.comp w h0).congr_of_eventuallyEq h1
    · have h1 : tw D q f =ᶠ[𝓝 w] f := by
        by_cases hq : q.im = 0
        · have : 0 < w.im := lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨hq, h2⟩) (Ne.symm hi)
          filter_upwards [im_pos_nhds this] with z hz; simp [tw, not_lt.2 hz.le]
        · exact Eventually.of_forall fun z => by simp [tw, hq]
      exact h0.congr_of_eventuallyEq h1

/-- Integration by parts against a compactly supported smooth function. -/
lemma ibp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : ℂ → ℝ} {f : ℂ → W}
    {S : Set ℂ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) (v : ℂ) :
    ∫ z, fderiv ℝ η z v • f z = - ∫ z, η z • fderiv ℝ f z v := by
  have hcont : ∀ (a : ℂ → ℝ) (g : ℂ → W), Continuous a → tsupport a ⊆ tsupport η →
      (∀ z ∈ S, ContinuousAt g z) → Integrable fun z => a z • g z := by
    intro a g ha has hg
    have hac : HasCompactSupport a := hηc.of_isClosed_subset (isClosed_tsupport a) has
    refine Continuous.integrable_of_hasCompactSupport ?_ hac.smul_right
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport a
    · exact ha.continuousAt.smul (hg z (hs (has hz)))
    · have : (fun z => a z • g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw; simp [hw]
      exact continuousAt_const.congr this.symm
  have hd : Continuous fun z => fderiv ℝ η z v :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (𝕜 := ℝ)
    (f := η) (g := f) (v := v)
    (hcont _ f hd (tsupport_fderiv_apply_subset ℝ v) fun z hz => (hf z hz).continuousAt)
    (hcont η _ hη.continuous le_rfl fun z hz =>
      ((hf z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const)
    (hcont η f hη.continuous le_rfl fun z hz => (hf z hz).continuousAt)
    (fun z _ => hη.differentiable (by simp) z)
    (fun z hz => (hf z (hs hz)).differentiableAt (by norm_num))
  rw [h1, neg_neg]

end CaseFree
