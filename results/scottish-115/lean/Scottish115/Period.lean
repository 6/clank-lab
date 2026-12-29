import Scottish115.Setup

/-! Time on a long circle. We use closed intervals, including both representatives
of the seam. -/

noncomputable section
open Set
namespace Scottish115

def Modulo (P s t : ℝ) : Prop := ∃ k : ℤ, s = t + k * P

def Window (P s : ℝ) : Prop := s ∈ Icc (-(P/2)) (P/2)

variable {P s t : ℝ}

theorem Modulo.refl (P s : ℝ) : Modulo P s s := ⟨0, by simp⟩

theorem Modulo.symm (h : Modulo P s t) : Modulo P t s := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [Int.cast_neg]; linarith⟩

theorem Modulo.add (h : Modulo P s t) (a : ℝ) : Modulo P (s+a) (t+a) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩

theorem Modulo.neg (h : Modulo P s t) : Modulo P (-s) (-t) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [Int.cast_neg]; linarith⟩

theorem Modulo.trichotomy (hP : 0 < P) (h : Modulo P s t) :
    s = t ∨ s + P ≤ t ∨ t + P ≤ s := by
  obtain ⟨k, hk⟩ := h
  rcases lt_trichotomy k 0 with h | rfl | h
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact Or.inr (Or.inl (by linarith [mul_le_mul_of_nonneg_right hk' hP.le]))
  · exact Or.inl (by simpa using hk)
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact Or.inr (Or.inr (by linarith [mul_le_mul_of_nonneg_right hk' hP.le]))

theorem modulo_rep (hP : 0 < P) (s a : ℝ) :
    ∃ t ∈ Icc a (a+P), Modulo P s t := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hP s a
  exact ⟨_, Ico_subset_Icc_self hk, k, by rw [zsmul_eq_mul, sub_add_cancel]⟩

theorem window_rep (hP : 0 < P) (s : ℝ) :
    ∃ t, Window P t ∧ Modulo P s t := by
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := modulo_rep hP s (-(P/2))
  exact ⟨t, ⟨ht, by linarith⟩, he⟩

theorem Window.neg (h : Window P s) : Window P (-s) :=
  ⟨neg_le_neg h.2, neg_le.mp h.1⟩

theorem Window.of_abs (h : |s| ≤ P/2) : Window P s := abs_le.mp h

/-- On a closed period the only extra identification is between endpoints. -/
private theorem endpoints (hP : 0 < P) {a b : ℝ} (hab : b = a + P)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Modulo P s t ↔ s = t ∨ (s = a ∧ t = b) ∨ (s = b ∧ t = a) := by
  constructor
  · rintro hm
    rcases hm.trichotomy hP with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)
    · exact Or.inr (Or.inr ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Modulo.refl _ _
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩

theorem reparam_iff (hP : 0 < P) {w : ℝ → ℝ} (hw : StrictMono w)
    (he : w (P/2) = w (-(P/2)) + P) (hs : Window P s) (ht : Window P t) :
    Modulo P (w s) (w t) ↔ Modulo P s t := by
  rw [endpoints hP he ⟨hw.monotone hs.1, hw.monotone hs.2⟩
      ⟨hw.monotone ht.1, hw.monotone ht.2⟩,
    endpoints hP (show P/2 = -(P/2)+P by ring) hs ht]
  simp only [hw.injective.eq_iff]

/-- A step in either time direction. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

end Scottish115
