import Binding.Cutoff

noncomputable section
namespace SixSeven.Binding
open Set

theorem Cutoff.lipschitz {G : ℝ → ℝ} (hG : Cutoff G) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, |G x - G y| ≤ L * |x-y| := by
  have hab : (-0.9 : ℝ) ≤ -0.6 := by norm_num
  let p := projIcc _ _ hab
  have he (x : ℝ) : G x = G (p x) := by
    unfold p
    rcases le_total x (-0.9) with h|h
    · rw [projIcc_of_le_left hab h, hG.one _ h]
      exact (hG.one _ le_rfl).symm
    rcases le_total (-0.6) x with h'|h'
    · rw [projIcc_of_right_le hab h', hG.zero _ h']
      exact (hG.zero _ le_rfl).symm
    rw [projIcc_of_mem hab ⟨h,h'⟩]
  obtain ⟨K,hK⟩ := hG.smooth.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc _ _) (isCompact_Icc (a := -0.9) (b := -0.6))
  refine ⟨K+1, by positivity, fun x y => ?_⟩
  rw [he x,he y,← Real.dist_eq,← Real.dist_eq]
  have hd : dist (p x : ℝ) (p y : ℝ) ≤ dist x y := by
    change dist (p x) (p y) ≤ dist x y
    simpa using (LipschitzWith.projIcc hab).dist_le_mul x y
  exact (hK.dist_le_mul _ (p x).2 _ (p y).2).trans
    (mul_le_mul (by linarith) hd dist_nonneg (by positivity))

lemma Cutoff.growth {G : ℝ → ℝ} (hG : Cutoff G) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, |G x - G y| ≤ L * |x-y|) {x y d : ℝ}
    (hd : 0 ≤ d) (he : x - y ≤ d) :
    G y - G x ≤ L * d := by
  rcases le_total x y with hp|hp
  · exact (sub_nonpos.mpr (hG.decreasing hp)).trans (mul_nonneg hL hd)
  · have hi := h y x
    rw [abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr hp)] at hi
    exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left he hL))

end SixSeven.Binding
