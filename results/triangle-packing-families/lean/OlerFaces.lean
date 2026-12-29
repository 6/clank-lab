import OlerGeometry

/-! Empty-circle triangles. Every occupied side has a partner or
contributes a hull edge. This needs only a minimum over a finite set. -/
namespace TrianglePacking.Oler
noncomputable section
variable {I : Type} {p : I → Pt} {a b c d : I}

structure Generic (p : I → Pt) : Prop where
  xs : ∀ a b, a ≠ b → (p a).1 ≠ (p b).1
  line : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → area (p a) (p b) (p c) ≠ 0
  circle : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    inc (p a) (p b) (p c) (p d) ≠ 0

def Face (p : I → Pt) (a b c : I) :=
  0 < area (p a) (p b) (p c) ∧ ∀ d, 0 ≤ inc (p a) (p b) (p c) (p d)

def Rim (p : I → Pt) (a b : I) :=
  a ≠ b ∧ ∀ c, 0 ≤ area (p a) (p b) (p c)

theorem Face.rot (h : Face p a b c) : Face p b c a :=
  ⟨by rw [← area_rot]; exact h.1,fun d => by rw [← inc_rot]; exact h.2 d⟩

theorem Face.ne (h : Face p a b c) : a ≠ b := by
  rintro rfl
  simpa [area] using h.1

theorem Face.unique (hg : Generic p) (h : Face p a b c) (h' : Face p a b d) : c = d := by
  by_contra hn
  apply hg.circle a b c d h.ne h.rot.rot.ne.symm h'.rot.rot.ne.symm h.rot.ne h'.rot.ne hn
  have hh := h'.2 c
  rw [inc_last] at hh
  linarith [h.2 d]

theorem Face.not_rim (h : Face p a b c) : ¬Rim p b a := by
  intro hr
  have hh := hr.2 c
  rw [area_flip] at hh
  linarith [h.1]

variable [Fintype I]

theorem best {a b : I} (hn : a ≠ b) (hr : ¬Rim p b a) :
    ∃ c, 0 < area (p a) (p b) (p c) ∧
      ∀ d, 0 < area (p a) (p b) (p d) → 0 ≤ inc (p a) (p b) (p c) (p d) := by
  classical
  let A := fun c => area (p a) (p b) (p c)
  let D := fun c => dot (p a) (p b) (p c)
  let S := Finset.univ.filter fun c => 0 < A c
  have hs : S.Nonempty := by
    by_contra h
    refine hr ⟨hn.symm,fun c => ?_⟩
    rw [area_flip,neg_nonneg]
    exact le_of_not_gt fun h' => h ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩
  obtain ⟨c,hc,hm⟩ := S.exists_min_image (fun c => D c / A c) hs
  have hc' := (Finset.mem_filter.mp hc).2
  refine ⟨c,hc',fun d hd => ?_⟩
  have hh := (div_le_div_iff₀ hc' hd).mp (hm d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩))
  exact sub_nonneg.mpr hh

theorem Rim.next (hg : Generic p) (h : Rim p a b) (hr : ¬Rim p b a) : ∃ c, Face p a b c := by
  obtain ⟨c,hc,hm⟩ := best h.1 hr
  refine ⟨c,hc,fun d => ?_⟩
  rcases (h.2 d).eq_or_lt with he | he
  · have eq : a = d ∨ b = d := by
      by_contra! hn
      exact hg.line a b d h.1 hn.1 hn.2 he.symm
    rcases eq with rfl | rfl <;> unfold inc dot area sq <;> apply le_of_eq <;> ring
  · exact hm d he

theorem Face.partner (h : Face p a b c) (hr : ¬Rim p a b) :
    ∃ d, Face p b a d := by
  obtain ⟨d,hd,hm⟩ := best h.ne.symm hr
  refine ⟨d,hd,fun e => ?_⟩
  have hd' : area (p a) (p b) (p d) < 0 := by rw [area_flip] at hd; linarith
  rcases lt_or_ge (area (p a) (p b) (p e)) 0 with he | he
  · exact hm _ (by rw [area_flip]; linarith)
  rw [inc_flip,inc,neg_nonneg]
  have h1 := h.2 d
  have h2 := h.2 e
  unfold inc at h1 h2
  apply nonpos_of_mul_nonpos_left _ h.1
  linarith only [mul_nonneg h1 he,mul_nonpos_of_nonneg_of_nonpos h2 hd'.le]

omit [Fintype I] in
theorem paired (hab : 1 ≤ sq (p a) (p b)) (h : Face p a b c) (h' : Face p b a d) :
    0 ≤ weight (p a) (p b) (p c) + weight (p b) (p a) (p d) := by
  have hs := h.2 d
  unfold inc at hs
  rw [weight,weight,dot_flip (p a) (p b),area_flip (p a) (p b),len_sym (p b) (p a)]
  have hc := h.1
  have hd := h'.1
  rw [area_flip] at hd
  have hh := len_ge hab
  split_ifs <;> first | linarith | nlinarith

end
end TrianglePacking.Oler
