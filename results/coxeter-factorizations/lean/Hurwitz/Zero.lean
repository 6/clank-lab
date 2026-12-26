import Hurwitz.Orbit

/-! A line whose only root is `0` passes through `0`. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

lemma b_mem : S.b ∈ S.loc.target := by
  have := S.loc.map_source S.loc_mem
  rwa [S.loc_coe] at this

lemma loc_symm_b : S.loc.symm S.b = S.v := by
  have := S.loc.left_inv S.loc_mem
  rwa [S.loc_coe] at this

/-- The local inverse of `f` at a regular point is `C¹`. -/
lemma homeo_symm {φ : OpenPartialHomeomorph V (Fin S.n → ℂ)} (hφ : ⇑φ = S.f) {x : V}
    (hx : x ∈ φ.source) (hr : S.Reg (S.f x)) : ContDiffAt ℂ 1 φ.symm (S.f x) := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e : V ≃L[ℂ] (Fin S.n → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ S.f x).toLinearMap (S.bij x hr)).toContinuousLinearEquiv
  have h1 : HasFDerivAt S.f (e : V →L[ℂ] (Fin S.n → ℂ)) x :=
    (S.smooth.differentiable (by simp) x).hasFDerivAt
  have h2 : φ.symm (S.f x) = x := by rw [← hφ]; exact φ.left_inv hx
  have h3 : S.f x ∈ φ.target := by rw [← hφ]; exact φ.map_source hx
  refine φ.contDiffAt_symm h3 (f₀' := e) ?_ ?_
  · rw [h2, hφ]; exact h1
  · rw [h2, hφ]; exact S.smooth.contDiffAt

/-- Lifts of holomorphic maps are holomorphic. -/
lemma lift_diff {L : ℂ → V} {φ : ℂ → Fin S.n → ℂ} {z : ℂ} (hL : ContinuousAt L z)
    (hf : ∀ᶠ w in 𝓝 z, S.f (L w) = φ w) (hφ : DifferentiableAt ℂ φ z) (hr : S.Reg (φ z)) :
    DifferentiableAt ℂ L z := by
  have h0 : S.f (L z) = φ z := hf.self_of_nhds
  obtain ⟨ψ, h1, h2⟩ := S.exists_homeo (x := L z) (by rw [h0]; exact hr)
  have h3 : DifferentiableAt ℂ ψ.symm (φ z) := by
    rw [← h0]; exact (S.homeo_symm h2 h1 (by rw [h0]; exact hr)).differentiableAt (by simp)
  refine (h3.comp z hφ).congr_of_eventuallyEq ?_
  filter_upwards [hf, hL.eventually (ψ.open_source.mem_nhds h1)] with w h4 h5
  rw [Function.comp, ← h4, ← h2, ψ.left_inv h5]

/-- The local inverse at `b` is Lipschitz near `b`. -/
lemma exists_lip : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ball S.b ε ⊆ S.loc.target ∧
    ∀ p ∈ ball S.b ε, ∀ q ∈ ball S.b ε, ‖S.loc.symm p - S.loc.symm q‖ ≤ C * ‖p - q‖ := by
  obtain ⟨K, t, ht, h⟩ := (S.homeo_symm S.loc_coe S.loc_mem S.reg).exists_lipschitzOnWith
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem ht (S.loc.open_target.mem_nhds S.b_mem))
  refine ⟨K, ε, K.2, hε, fun p hp => (hb hp).2, fun p hp q hq => ?_⟩
  exact h.norm_sub_le (hb hp).1 (hb hq).1

/-- Points of a bounded set have bounded preimages. -/
lemma exists_bdd : ∃ m, 0 < m ∧ ∀ x : V, ‖x‖ ≤ 1 + ‖S.f x‖ / m := by
  obtain ⟨m, hm, h⟩ := S.exists_lower
  refine ⟨m, hm, fun x => ?_⟩
  by_cases h1 : 1 ≤ ‖x‖
  · have : ‖x‖ ≤ ‖S.f x‖ / m := by rw [le_div_iff₀ hm, mul_comm]; exact h x h1
    linarith
  · have : 0 ≤ ‖S.f x‖ / m := by positivity
    linarith

theorem ll_zero {a : Fin S.n → ℂ} (h : ∀ z ≠ 0, S.Reg (S.pt a z)) : a = 0 := by
  obtain ⟨C, ε, hC, hε, hbt, hlip⟩ := S.exists_lip
  obtain ⟨m, hm, hbd⟩ := S.exists_bdd
  -- the substitution `z = e^{hw}`
  set φ : ℂ → Fin S.n → ℂ := fun w => S.pt a (exp (S.h * w)) with hφ
  have hφd : Differentiable ℂ φ := by
    intro w; unfold φ pt; fun_prop
  have hφr : ∀ w, S.Reg (φ w) := fun w => h _ (exp_ne_zero _)
  set u : ℂ → Fin S.n → ℂ := fun w i => S.b i + exp (-(S.d i * w)) * a i with hu
  have huc : Continuous u := by unfold u; fun_prop
  have hub : ∀ w : ℂ, 0 ≤ w.re → ‖u w - S.b‖ ≤ Real.exp (-2 * w.re) * ‖a‖ := by
    intro w hw
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 : (u w - S.b) i = exp (-(S.d i * w)) * a i := by simp [u]
    rw [h1, norm_mul, norm_exp]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (norm_le_pi_norm a i) (norm_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ≤ S.d i := by exact_mod_cast S.two_le i
    have h3 : (-(S.d i * w) : ℂ).re = -(S.d i * w.re) := by simp
    rw [h3]; nlinarith
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℂ, R < w.re → u w ∈ ball S.b ε := by
    have h1 : Tendsto (fun r : ℝ => Real.exp (-2 * r) * ‖a‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => -2 * r) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h2).mul_const ‖a‖
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually (Iio_mem_nhds hε))
    refine ⟨max R 0, le_max_right _ _, fun w hw => ?_⟩
    rw [mem_ball, dist_eq_norm]
    exact (hub w ((le_max_right _ _).trans hw.le)).trans_lt (hR _ ((le_max_left _ _).trans hw.le))
  set ψ : ℂ → V := fun w => exp w • S.loc.symm (u w) with hψ
  have hbh : ∀ i (w : ℂ), exp w ^ S.d i * S.b i = exp (S.h * w) * S.b i := by
    intro i w
    by_cases hd : S.d i = S.h
    · rw [hd, ← exp_nat_mul]
    · rw [S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]; simp
  have hψf : ∀ w : ℂ, R < w.re → S.f (ψ w) = φ w := by
    intro w hw
    funext i
    have h1 : S.f (S.loc.symm (u w)) = u w := by
      rw [← S.loc_coe]; exact S.loc.right_inv (hbt (hR w hw))
    rw [hψ, S.hom, h1]
    simp only [u, φ, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, hbh, ← mul_assoc, ← exp_nat_mul, ← exp_add, add_neg_cancel, exp_zero, one_mul,
      add_comm]
  have hH : Convex ℝ {w : ℂ | R < w.re} := convex_halfSpace_re_gt R
  have hw0 : ((R + 1 : ℝ) : ℂ) ∈ {w : ℂ | R < w.re} := by
    change R < ((R + 1 : ℝ) : ℂ).re; rw [ofReal_re]; linarith
  obtain ⟨L, hL, hL0, hLf⟩ := S.lift_exists isOpen_univ convex_univ hφd.continuous.continuousOn
    (fun w _ => hφr w) (mem_univ ((R + 1 : ℝ) : ℂ)) (hψf _ hw0)
  have hLc : Continuous L := continuousOn_univ.1 hL
  have hψc : ContinuousOn ψ {w : ℂ | R < w.re} := by
    refine continuous_exp.continuousOn.smul ?_
    exact S.loc.continuousOn_symm.comp huc.continuousOn fun w hw => hbt (hR w hw)
  have hLψ : ∀ w ∈ {w : ℂ | R < w.re}, L w = ψ w :=
    S.lift_unique hH.isPreconnected hLc.continuousOn hψc
      (fun w _ => by rw [hLf w (mem_univ _)]; exact hφr w)
      (fun w hw => by rw [hLf w (mem_univ _), hψf w hw]) hw0 hL0
  have hLd : Differentiable ℂ L := fun w => S.lift_diff hLc.continuousAt
    (Eventually.of_forall fun w => hLf w (mem_univ _)) (hφd w) (hφr w)
  -- the difference with the lift for `a = 0`
  set D : ℂ → V := fun w => L w - exp w • S.v with hD
  have hDd : Differentiable ℂ D := hLd.sub (differentiable_exp.smul_const _)
  have hDb : ∀ w : ℂ, R < w.re → ‖D w‖ ≤ C * ‖a‖ * Real.exp (-w.re) := by
    intro w hw
    have h1 : D w = exp w • (S.loc.symm (u w) - S.loc.symm S.b) := by
      rw [hD]; simp only; rw [hLψ w hw, S.loc_symm_b, smul_sub]
    have h2 := (hlip _ (hR w hw) _ (mem_ball_self hε)).trans
      (mul_le_mul_of_nonneg_left (hub w (hR0.trans hw.le)) hC)
    rw [h1, norm_smul, norm_exp]
    calc _ ≤ Real.exp w.re * (C * (Real.exp (-2 * w.re) * ‖a‖)) := by gcongr
      _ = C * ‖a‖ * (Real.exp w.re * Real.exp (-2 * w.re)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hbdd : Bornology.IsBounded (range D) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max (C * ‖a‖) (1 + (‖a‖ + Real.exp (S.h * R) * ‖S.b‖) / m +
      Real.exp R * ‖S.v‖), ?_⟩
    rintro _ ⟨w, rfl⟩
    rcases lt_or_ge R w.re with hw | hw
    · refine le_max_of_le_left ((hDb w hw).trans ?_)
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      linarith
    · refine le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add ((hbd _).trans ?_) ?_))
      · rw [hLf w (mem_univ _)]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_exp]
        gcongr
        simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
        gcongr
      · rw [norm_smul, norm_exp]; gcongr
  obtain ⟨k, hk⟩ := hDd.exists_const_forall_eq_of_bounded hbdd
  have hk0 : k = 0 := by
    have h1 : Tendsto (fun r : ℝ => C * ‖a‖ * Real.exp (-r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (C * ‖a‖)
    refine norm_le_zero_iff.1 (ge_of_tendsto h1 ?_)
    filter_upwards [eventually_gt_atTop R] with r hr
    have := hDb (r : ℂ) (by simpa using hr)
    rwa [hk, ofReal_re] at this
  have h1 : L 0 = exp 0 • S.v := by
    have := hk 0; rw [hk0] at this; exact sub_eq_zero.1 this
  have h2 := hLf 0 (mem_univ _)
  rw [h1, exp_zero, one_smul] at h2
  have h3 : φ 0 = a + S.b := by simp [φ, pt]
  rw [h3] at h2
  exact add_eq_right.1 (show a + S.b = S.b from h2.symm)

end Inv

end CaseFree
