import Scottish115.Motion

/-! Propagate one unit of information across the seams in the lifted tubes. -/

open Set
noncomputable section
namespace Scottish115

theorem Motion.translated (U : Motion) {θ P : ℝ} {p q : S3}
    (A : Tubes (U.R θ) P (Slice p q)) (z : Slice p q) (t : ℝ) (i : ℤ) :
    A.ψ (i+t) z = U.R (i*θ) (A.ψ t z) := by
  induction i using Int.induction_on with
  | zero => simp [U.zero]
  | succ i ih =>
    push_cast at *
    rw [show (i:ℝ)+1+t = i+t+1 by ring, ← A.translate, ih, ← U.add]
    ring_nf
  | pred i ih =>
    push_cast at *
    apply (U.R θ).injective
    rw [A.translate, show -(i:ℝ)-1+t+1 = -i+t by ring, ih, ← U.add]
    ring_nf

private theorem seam_le {δ η : ℝ} (hδ : δ ≤ 1) (hη : 0 < η)
    {f : ℝ → S3}
    (h : ∀ (i : ℤ) (u v : unitInterval), |u.val-v.val| < δ →
      dist (f (i+u.val)) (f (i+v.val)) < η/2)
    {s t : ℝ} (hle : s ≤ t) (hst : |s-t| < δ) : dist (f s) (f t) < η := by
  have hs := Int.floor_le s
  have hs' := Int.lt_floor_add_one s
  have hts := (abs_lt.mp hst).1
  have h' (i : ℤ) (a b : ℝ) (h₁ : i ≤ a) (h₂ : a ≤ b)
      (h₃ : b ≤ i+1) (h₄ : b-a < δ) : dist (f a) (f b) < η/2 := by
    have h₅ := h i ⟨a-i, by constructor <;> linarith⟩ ⟨b-i, by constructor <;> linarith⟩
    simp only [add_sub_cancel,
      sub_sub_sub_cancel_right] at h₅
    exact h₅ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  by_cases ht : t ≤ (⌊s⌋:ℝ)+1
  · exact (h' ⌊s⌋ s t hs hle ht (by linarith)).trans (by linarith)
  · have h₁ := h' ⌊s⌋ s _ hs hs'.le le_rfl (by linarith)
    have h₂ := h' (⌊s⌋+1) ((⌊s⌋:ℝ)+1) t (by simp) (le_of_not_ge ht)
      (by push_cast; linarith) (by linarith)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by ring))

theorem seam {δ η : ℝ} (hδ : δ ≤ 1) (hη : 0 < η)
    {f : ℝ → S3}
    (h : ∀ (i : ℤ) (u v : unitInterval), |u.val-v.val| < δ →
      dist (f (i+u.val)) (f (i+v.val)) < η/2)
    {s t : ℝ} (hst : |s-t| < δ) : dist (f s) (f t) < η := by
  rcases le_total s t with hle | hle
  · exact seam_le hδ hη h hle hst
  · rw [dist_comm]
    exact seam_le hδ hη h hle (by rwa [abs_sub_comm])

theorem four_arcs {s : ℝ} (hs : |s| ≤ 2) :
    ∃ (i : ℤ) (t : unitInterval), -2 ≤ i ∧ i ≤ 1 ∧ s = i+t.val := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  by_cases he : s = 2
  · exact ⟨1, 1, by decide, le_rfl, by simp [he]; norm_num⟩
  have ha := Int.floor_le s
  have hb := Int.lt_floor_add_one s
  exact ⟨⌊s⌋, ⟨s-⌊s⌋, by constructor <;> linarith⟩,
    by have : -2 < ⌊s⌋ + 1 := by exact_mod_cast (show (-2:ℝ) < ⌊s⌋+1 by linarith)
       omega,
    by have : ⌊s⌋ < 2 := by exact_mod_cast (show (⌊s⌋:ℝ) < 2 by linarith [lt_of_le_of_ne hr he])
       omega, by simp⟩

end Scottish115
