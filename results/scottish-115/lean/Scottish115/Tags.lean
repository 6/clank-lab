import Scottish115.Perturb
open Set Complex
open scoped ContDiff
noncomputable section
namespace Scottish115.Ribbon
open Hopf

variable {p q : S3}
open scoped Classical

instance marksFinite : Finite (Mark p q) :=
  (show ({x | x = p ∨ x = q} : Set S3).Finite from
    (Set.finite_singleton p).union (Set.finite_singleton q)).to_subtype

theorem smooth_phase : ContDiff ℝ ∞ phase := by
  unfold phase
  exact (ofRealCLM.contDiff.mul contDiff_const).cexp

theorem phase_ne (t : ℝ) : phase t ≠ 0 := exp_ne_zero _

theorem deriv_phase_ne (t : ℝ) : deriv phase t ≠ 0 := by
  let c : ℂ := 2 * ↑Real.pi * I
  have h : HasDerivAt phase (phase t * ((1:ℝ) * c)) t :=
    (((hasDerivAt_id' t).ofReal_comp).mul_const c).cexp
  rw [h.deriv, ofReal_one, one_mul]
  exact mul_ne_zero (phase_ne _) (mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

/-- Two unit circles tangent only at the origin. A single vector pair
perturbs either component, and the offsets vanish at all integer times. -/
def tag (m : Mark p q) : ℝ → ℂ :=
  if m.val = p then fun t => phase t - 1 else fun t => 1 - phase t

theorem smooth_tag (m : Mark p q) : ContDiff ℝ ∞ (tag m) := by
  have := smooth_phase
  unfold tag
  split <;> fun_prop

theorem deriv_tag_ne (m : Mark p q) (t : ℝ) : deriv (tag m) t ≠ 0 := by
  have h := (smooth_phase.differentiable (by simp) t).hasDerivAt
  unfold tag
  split
  · rw [(h.sub_const _).deriv]
    exact deriv_phase_ne t
  · rw [(h.const_sub _).deriv]
    exact neg_ne_zero.mpr (deriv_phase_ne t)

theorem tag_bound (m : Mark p q) (t : ℝ) : ‖tag m t‖ ≤ 2 := by
  unfold tag
  split <;> exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem tag_shift (m : Mark p q) (t : ℝ) (j : ℤ) : tag m (t+j) = tag m t := by
  unfold tag
  split <;> simp [phase_add, phase_int]

theorem tag_zero (m : Mark p q) (t : ℝ) : tag m t = 0 ↔ phase t = 1 := by
  unfold tag
  split <;> rw [sub_eq_zero]
  exact eq_comm

private theorem tangent {s t : ℝ} (h : phase s - 1 = 1 - phase t) :
    phase s - 1 = 0 := by
  have v := parallelogram_law_with_norm ℂ (1:ℂ) (phase s - 1)
  rw [add_sub_cancel, h, sub_sub_cancel, ← h, norm_one, phase_norm, phase_norm] at v
  exact norm_eq_zero.mp (by nlinarith)

theorem tag_eq {m n : Mark p q} {s t : ℝ} (h : tag m s = tag n t)
    (hs : tag m s ≠ 0) : m = n ∧ phase s = phase t := by
  unfold tag at h hs
  split_ifs at h hs with hm hn hn
  · exact ⟨Subtype.ext (hm.trans hn.symm), sub_left_inj.mp h⟩
  · exact (hs (tangent h)).elim
  · exact (hs (h.trans (tangent h.symm))).elim
  · exact ⟨Subtype.ext ((m.prop.resolve_left hm).trans (n.prop.resolve_left hn).symm),
      sub_right_inj.mp h⟩

def first (θ : ℝ) (m : Mark p q) (t : ℝ) := phase (θ*t) * tag m t
def second (θ : ℝ) (m : Mark p q) (t : ℝ) := first θ m t * tag m t

theorem smooth_first (θ : ℝ) (m : Mark p q) : ContDiff ℝ ∞ (first θ m) :=
  (smooth_phase.comp (contDiff_const.mul contDiff_id)).mul (smooth_tag m)

theorem smooth_second (θ : ℝ) (m : Mark p q) : ContDiff ℝ ∞ (second θ m) :=
  (smooth_first θ m).mul (smooth_tag m)

theorem no_tangent {θ : ℝ} {m : Mark p q} {t : ℝ} {c : ℂ}
    (h : deriv (first θ m) t = c * first θ m t ∧
         deriv (second θ m) t = c * second θ m t) : False := by
  obtain ⟨h₁,h₂⟩ := h
  have hd := (smooth_tag m).differentiable (by simp) t
  unfold second at h₂
  rw [deriv_fun_mul ((smooth_first θ m).differentiable (by simp) t) hd, h₁, mul_assoc,
    add_eq_left] at h₂
  have hz := (mul_eq_zero.mp h₂).resolve_right (deriv_tag_ne m t)
  have he := (mul_eq_zero.mp hz).resolve_left (phase_ne _)
  have du : Differentiable ℝ (fun u => phase (θ*u)) := by
    have := smooth_phase.differentiable (by simp)
    fun_prop
  rw [hz, mul_zero] at h₁
  unfold first at h₁
  rw [deriv_fun_mul (du t) hd, he, mul_zero, zero_add] at h₁
  exact mul_ne_zero (phase_ne _) (deriv_tag_ne m _) h₁

end Scottish115.Ribbon
