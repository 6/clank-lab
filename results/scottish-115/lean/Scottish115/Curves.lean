import Scottish115.Smooth

/-! Arbitrarily accurate disjoint equivariant cores, with explicit
complex independence of velocity and position. -/

noncomputable section
open Set
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf
variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ}

private theorem bend_bound {P : V × V} {F : ℝ → V} {ε : ℝ}
    (hP : ‖P‖ < ε / 16) (θ : ℝ) (m : Mark p q) (t : ℝ) :
    dist (bend F (first θ m) (second θ m) P t) (F t) < ε / 2 := by
  have ha : ‖first θ m t‖ ≤ 2 := by simpa [first, norm_mul] using tag_bound m t
  have hb : ‖second θ m t‖ ≤ 4 := by
    rw [second, norm_mul]
    exact (mul_le_mul ha (tag_bound _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [bend, dist_eq_norm, add_sub_cancel_left]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, norm_smul]
  have h₁ := mul_le_mul ha (norm_fst_le P) (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb (norm_snd_le P) (norm_nonneg _) (by norm_num)
  linarith [norm_nonneg P]

theorem approximate (B : Base p q T Q) (c : ∀ m : Mark p q, Path m.val (T m.val))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : Curves B, ∀ m (t : unitInterval), dist (C.g m t) (B.H.symm (c m t)).val < ε := by
  choose F hF shift start close using fun m : Mark p q =>
    smoothTwist B _ (c m) (half_pos hε)
  obtain ⟨P,hP,hc,ht⟩ := perturb F (first B.θ) (second B.θ) hF
    (smooth_first _) (smooth_second _) (show 0 < ε/16 by positivity)
  let g := fun m => bend (F m) (first B.θ m) (second B.θ m) P
  have hg (m) (t : unitInterval) : dist (g m t) (B.H.symm (c m t)).val < ε :=
    lt_of_le_of_lt (dist_triangle _ (F m t) _) (by
      have h : dist (g m t) (F m t) < ε/2 := bend_bound hP _ _ _
      linarith [close m t])
  have gs (m) (t : ℝ) (j : ℤ) : g m (t+j) = phase (B.θ*j) • g m t := by
    have ha : first B.θ m (t+j) = phase (B.θ*j) * first B.θ m t := by
      unfold first
      rw [tag_shift, mul_add, phase_add]
      ring
    simp only [g, bend, shift, second, ha, tag_shift, mul_assoc, mul_smul, smul_add]
  have g₀ (m) : g m 0 = (B.H.symm m.val).val := by
    have h := (tag_zero m 0).mpr phase_zero
    simp [g, bend, second, first, h, start]
  have gn (m) (t : ℝ) : g m t ≠ 0 := by
    obtain ⟨s,hs,j,hj⟩ := modulo_rep zero_lt_one t 0
    let u : unitInterval := ⟨s, by simpa using hs⟩
    have hn : g m s ≠ 0 := by
      intro h
      have he : g m u = 0 := h
      have ha := (hg m u).trans_le hε₁
      simp [he] at ha
    rw [hj, mul_one, gs]
    exact smul_ne_zero (phase_ne _) hn
  refine ⟨⟨g, fun m => bend_smooth (hF m) (smooth_first _ _) (smooth_second _ _) P,
    gs, g₀, gn, fun m t d he => no_tangent (ht m t d he), ?_⟩, hg⟩
  exact fun m n s t r hr he => separated B gs g₀ gn m n s t r hr he (hc m n s t r he)

end Scottish115.Ribbon
