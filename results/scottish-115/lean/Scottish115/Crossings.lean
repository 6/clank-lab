import Scottish115.Orbit

/-! Crossing times where the perturbation coefficients agree. -/

noncomputable section
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf
variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ}

/-- The curves upstairs, before dividing by their norms. -/
structure Curves (B : Base p q T Q) where
  g : Mark p q → ℝ → V
  smooth : ∀ m, ContDiff ℝ ∞ (g m)
  shift : ∀ m t (j : ℤ), g m (t + j) = phase (B.θ*j) • g m t
  start : ∀ m, g m 0 = (B.H.symm m.val).val
  ne : ∀ m t, g m t ≠ 0
  regular : ∀ m t (c : ℂ), deriv (g m) t ≠ c • g m t
  sep : ∀ m n s t (r : ℝ), 0 < r → g m s = (r:ℂ) • g n t →
    m = n ∧ Modulo Q s t

private theorem equal_tags {θ : ℝ} {m n : Mark p q} {s t r : ℝ} (hr : 0 < r)
    (h : first θ m s = r * first θ n t ∧ second θ m s = r * second θ n t) :
    phase s = phase t ∧ (m = n ∨ phase t = 1) := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hz : first θ m s = 0
  · have H : first θ n t = 0 := (mul_eq_zero.mp (h₁.symm.trans hz)).resolve_left
      (Complex.ofReal_ne_zero.mpr hr.ne')
    have hs := (tag_zero m s).mp ((mul_eq_zero.mp hz).resolve_left (phase_ne _))
    have ht := (tag_zero n t).mp ((mul_eq_zero.mp H).resolve_left (phase_ne _))
    exact ⟨hs.trans ht.symm, Or.inr ht⟩
  unfold second at h₂
  rw [← mul_assoc, ← h₁] at h₂
  obtain ⟨hm,ht⟩ := tag_eq (mul_left_cancel₀ hz h₂)
    (fun e => hz (by simp [first,e]))
  exact ⟨ht,Or.inl hm⟩

theorem phase_diff {s t : ℝ} (h : phase s = phase t) : ∃ j : ℤ, s = t + j := by
  have he : phase (s - t) = 1 := by
    apply mul_right_cancel₀ (phase_ne t)
    rw [← phase_add, sub_add_cancel, h, one_mul]
  obtain ⟨j,hj⟩ := phase_one he
  exact ⟨j, by linarith⟩

private theorem scale_one {v w : V} {r : ℝ} {s : ℝ} (hv : v ≠ 0)
    (h : ‖v‖ = ‖w‖) (hr : 0 < r) (he : phase s • v = (r:ℂ) • w) : r = 1 := by
  have hn := congrArg norm he
  rw [norm_smul, norm_smul, phase_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ← h] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) hn.symm

theorem separated (B : Base p q T Q) {g : Mark p q → ℝ → V}
    (shift : ∀ m t (j : ℤ), g m (t+j) = phase (B.θ*j) • g m t)
    (start : ∀ m, g m 0 = (B.H.symm m.val).val) (ne : ∀ m t, g m t ≠ 0)
    (m n : Mark p q) (s t r : ℝ) (hr : 0 < r) (e : g m s = (r:ℂ) • g n t)
    (h : first B.θ m s = r * first B.θ n t ∧ second B.θ m s = r * second B.θ n t) :
    m = n ∧ Modulo Q s t := by
  obtain ⟨he, hm⟩ := equal_tags hr h
  obtain ⟨j, rfl⟩ := phase_diff he
  rw [shift] at e
  have hit : phase (B.θ*j) • (B.H.symm m.val).val = (B.H.symm n.val).val := by
    rcases hm with rfl|ht
    · obtain rfl := scale_one (ne m t) rfl hr e
      rw [Complex.ofReal_one] at e
      have hk : phase (B.θ*j) = 1 := smul_left_injective ℂ (ne m t) e
      rw [hk, one_smul]
    · obtain ⟨k,rfl⟩ := phase_one ht
      have H (a : Mark p q) : g a k = phase (B.θ*k) • (B.H.symm a.val).val := by
        simpa [start] using shift a 0 k
      obtain rfl := scale_one (ne m k) (by rw [H,H]; simp [norm_smul]) hr e
      rw [Complex.ofReal_one, one_smul, H, H, smul_comm] at e
      simpa only [inv_smul_smul₀ (phase_ne (B.θ*k))] using
        congrArg (fun v : V => (phase (B.θ*k))⁻¹ • v) e
  obtain ⟨he,k,hk⟩ := B.mark_shift hit
  exact ⟨he,k,by rw [hk]⟩

end Scottish115.Ribbon
