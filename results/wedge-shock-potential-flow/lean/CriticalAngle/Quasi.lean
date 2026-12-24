import WedgeShock.Hessian

/-! # Quasiregular maps: any constant `K`

`ReshetnyakPlane` is the cited theorem, for `K ≥ 1` as in the definition of a quasiregular map.
`QuasiregularConstOrOpen` has any real `K`. For `0 ≤ K < 1` the constant can be raised to 1, since `det Df < 0`
is impossible. For `K < 0` the complex conjugate of `f` satisfies the condition with `max 1 |K|`. -/

open Set Complex

namespace CriticalAngle

open WedgeShock

/-- **Reshetnyak's theorem** for `C¹` maps in the plane; the quotation is at `Cited.Reshetnyak`. -/
def ReshetnyakPlane : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ) (K : ℝ), IsOpen U → IsConnected U → 1 ≤ K → ContDiffOn ℝ 1 f U →
    (∀ x ∈ U, ‖fderiv ℝ f x‖ ^ 2 ≤ K * (fderiv ℝ f x).det) →
    (∃ c, ∀ x ∈ U, f x = c) ∨ ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)

theorem det_nonneg_of {T : ℂ →L[ℝ] ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ‖T‖ ^ 2 ≤ K * T.det) : 0 ≤ T.det := by
  by_contra hn
  have h1 : ‖T‖ ^ 2 ≤ 0 := h.trans (mul_nonpos_of_nonneg_of_nonpos hK (not_le.1 hn).le)
  have h2 : T = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  apply hn
  rw [det_eq, h2]; simp

theorem quasiregular_of_reshetnyak (H : ReshetnyakPlane) : QuasiregularConstOrOpen := by
  intro G f K hG hc hf h
  rcases le_or_gt 0 K with hK | hK
  · refine H G f (max 1 K) hG hc (le_max_left _ _) hf fun x hx => (h x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (det_nonneg_of hK (h x hx))
  · have hfd : ∀ x, fderiv ℝ (fun y => conjCLE (f y)) x =
        (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x) := fun x => conjCLE.comp_fderiv
    have hdet : ∀ x, (fderiv ℝ (fun y => conjCLE (f y)) x).det = -(fderiv ℝ f x).det := fun x => by
      rw [hfd, det_eq, det_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, conj_re,
        conj_im]
      ring
    have hnorm : ∀ x, ‖fderiv ℝ (fun y => conjCLE (f y)) x‖ ≤ ‖fderiv ℝ f x‖ := fun x => by
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, norm_conj]
      exact (fderiv ℝ f x).le_opNorm z
    have hq : ∀ x ∈ G, ‖fderiv ℝ (fun y => conjCLE (f y)) x‖ ^ 2 ≤
        -K * (fderiv ℝ (fun y => conjCLE (f y)) x).det := fun x hx => by
      rw [hdet, neg_mul_neg]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2).trans (h x hx)
    rcases H G (fun y => conjCLE (f y)) (max 1 (-K)) hG hc (le_max_left _ _)
      (conjCLE.contDiff.comp_contDiffOn hf) fun x hx => (hq x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (det_nonneg_of (by linarith) (hq x hx)))
      with ⟨c, h1⟩ | h1
    · exact Or.inl ⟨conjCLE c, fun x hx => by rw [← h1 x hx]; simp⟩
    · refine Or.inr fun U hU hUo => ?_
      have h2 := conjCLE.toHomeomorph.isOpenMap _ (h1 U hU hUo)
      rw [image_image] at h2
      simpa using h2

end CriticalAngle
