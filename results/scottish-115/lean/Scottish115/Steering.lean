import Scottish115.Coordinates

/-! Three rotations of the second coordinate, with two fixed changes
of basis, suffice to steer any point to any other up to common phase. -/

noncomputable section
open Set Complex
namespace Scottish115.Hopf

def twist (s : ℝ) (x : M) : M :=
  point (z x) (phase s * w x) (by simp [sphere])

@[simp] theorem twist_z (t : ℝ) (x : M) : z (twist t x) = z x := rfl
@[simp] theorem twist_w (t : ℝ) (x : M) : w (twist t x) = phase t * w x := rfl

theorem cont_twist {X : Type*} [TopologicalSpace X] {s : X → ℝ} {x : X → M}
    (hs : Continuous s) (hx : Continuous x) : Continuous (fun t => twist (s t) (x t)) :=
  cont_coords _ (by simp only [twist_z]; exact cont_z.comp hx) ((phase_cont.comp hs).mul (cont_w.comp hx))

@[simp] theorem twist_zero (x : M) : twist 0 x = x := by apply coords <;> simp

theorem twist_add (s t : ℝ) (x : M) : twist (s+t) x = twist s (twist t x) := by
  apply coords <;> simp [phase_add, mul_assoc]

theorem twist_mod {s t : ℝ} (h : Modulo 1 s t) (x : M) : twist s x = twist t x := by
  apply coords <;> simp [phase_mod h]

theorem twist_rot (s t : ℝ) (x : M) : twist s (rot t x) = rot t (twist s x) := by
  apply coords <;> simp [mul_left_comm]

theorem twist_pole (s : ℝ) {x : M} (h : z x = 0) : twist s x = rot s x := by
  apply coords <;> simp [h]

private theorem sqrt_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

def mix (x : M) : M := by
  refine point ((z x + w x) / Real.sqrt 2) ((z x - w x) / Real.sqrt 2) ?_
  have h := parallelogram_law_with_norm ℂ (z x) (w x)
  rw [sphere] at h
  simp only [norm_div, norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

@[simp] theorem mix_z (x : M) : z (mix x) = (z x + w x) / Real.sqrt 2 := rfl
@[simp] theorem mix_w (x : M) : w (mix x) = (z x - w x) / Real.sqrt 2 := rfl

theorem mix_rot (s : ℝ) (x : M) : mix (rot s x) = rot s (mix x) := by
  apply coords <;> simp only [mix_z, mix_w, rot_z, rot_w] <;> ring

theorem mix_mix (x : M) : mix (mix x) = x := by
  have hn : (Real.sqrt 2:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  apply coords <;> simp only [mix_z, mix_w] <;> field_simp <;> rw [sqrt_sq] <;> ring

theorem cont_mix : Continuous mix := by
  apply cont_coords
  · exact (cont_z.add cont_w).div_const _
  · exact (cont_z.sub cont_w).div_const _

def mixing : M ≃ₜ M where
  toFun := mix
  invFun := mix
  left_inv := mix_mix
  right_inv := mix_mix
  continuous_toFun := cont_mix
  continuous_invFun := cont_mix

private theorem balance (x : M) :
    ∃ a : ℝ, ‖z (mix (twist a x))‖ = ‖w (mix (twist a x))‖ := by
  let f : ℝ → ℝ := fun a => ‖z (mix (twist a x))‖ - ‖w (mix (twist a x))‖
  have h := cont_mix.comp (cont_twist (continuous_id' (X := ℝ)) (continuous_const (y := x)))
  have hf : Continuous f := (cont_z.comp h).norm.sub (cont_w.comp h).norm
  have he : f (1/2) = -f 0 := by
    simp only [f, mix_z, mix_w, twist_z, twist_w, phase_half, phase_zero, neg_one_mul,
      one_mul, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]
  have hv : (0:ℝ) ∈ uIcc (f 0) (f (1/2)) := by
    rw [he, mem_uIcc]
    rcases le_total (f 0) 0 with ha | ha
    · exact Or.inl ⟨ha, by linarith⟩
    · exact Or.inr ⟨by linarith, ha⟩
  obtain ⟨a, _, h₁⟩ := intermediate_value_uIcc hf.continuousOn hv
  exact ⟨a, sub_eq_zero.mp h₁⟩

private theorem equalize {x y : M} (hx : ‖z x‖ = ‖w x‖) (hy : ‖z y‖ = ‖w y‖) :
    ∃ b s : ℝ, rot s (twist b x) = y := by
  have hv : ‖w x‖ = ‖w y‖ := by
    have h := sphere x
    have h' := sphere y
    rw [hx] at h
    rw [hy] at h'
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)).mp
      (by linarith)
  obtain ⟨s, hs⟩ := phase_match (hx.trans (hv.trans hy.symm))
  obtain ⟨t, ht⟩ := phase_match hv
  refine ⟨t-s, s, coords (by simpa using hs) ?_⟩
  rw [rot_w, twist_w, ← mul_assoc, ← phase_add, add_sub_cancel, ht]

theorem steer (x y : M) : ∃ a b c s : ℝ,
    rot s (twist c (mix (twist b (mix (twist a x))))) = y := by
  obtain ⟨a, ha⟩ := balance x
  obtain ⟨e, he⟩ := balance y
  obtain ⟨b, s, hb⟩ := equalize ha he
  refine ⟨a, b, -e, s, ?_⟩
  rw [← twist_rot, ← mix_rot, hb, mix_mix, ← twist_add, neg_add_cancel, twist_zero]

end Scottish115.Hopf
