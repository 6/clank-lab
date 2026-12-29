import OlerFaces

/-! Sum area contributions over directed edges. A triangle is counted
at its unique middle vertex in the first-coordinate ordering. -/
namespace TrianglePacking.Oler
noncomputable section
open scoped Classical
variable {I : Type} {p : I → Pt} {a b c : I}

def flag (q : Prop) : ℝ := if q then 1 else 0
theorem flag_nonneg (q : Prop) : 0 ≤ flag q := by unfold flag; split <;> norm_num

def mid (p : I → Pt) (a b c : I) :=
  flag (Face p a b c ∧ ((p b).1 < (p a).1 ∧ (p a).1 < (p c).1 ∨
    (p c).1 < (p a).1 ∧ (p a).1 < (p b).1))

def term (p : I → Pt) (a b c : I) :=
  if Face p a b c then flux (p a) (p b) - weight (p a) (p b) (p c) else 0

def cost (p : I → Pt) (a b : I) :=
  flag (Rim p a b)*(flux (p a) (p b)+len (p a) (p b))

def Spaced (p : I → Pt) := ∀ a b, a ≠ b → 1 ≤ sq (p a) (p b)

theorem cycle (hg : Generic p) (hs : Spaced p) (a b c : I) :
    mid p a b c + mid p b c a + mid p c a b ≤
    term p a b c + term p b c a + term p c a b := by
  by_cases h : Face p a b c
  · have hm : mid p a b c + mid p b c a + mid p c a b = 1 := by
      have h1 := hg.xs _ _ h.ne
      have h2 := hg.xs _ _ h.rot.ne
      have h3 := hg.xs _ _ h.rot.rot.ne
      simp only [mid,flag,h,h.rot,h.rot.rot,true_and]
      split_ifs <;> first | norm_num; done | exfalso; grind
    rw [hm]
    simp only [term,h,h.rot,h.rot.rot,↓reduceIte]
    linarith [local_bound h.1 (hs _ _ h.ne) (hs _ _ h.rot.ne) (hs _ _ h.rot.rot.ne),
      area_flux (p a) (p b) (p c)]
  · have h' : ¬Face p b c a := fun h' => h h'.rot.rot
    have h'' : ¬Face p c a b := fun h'' => h h''.rot
    simp [mid,flag,term,h,h',h'']

variable [Fintype I]

def bill (p : I → Pt) (a b : I) := (∑ c, term p a b c) + flag (Rim p a b)

theorem bill_of_face (hg : Generic p) (h : Face p a b c) :
    bill p a b = flux (p a) (p b) - weight (p a) (p b) (p c) + flag (Rim p a b) := by
  unfold bill
  rw [Finset.sum_eq_single c]
  · simp [term,h]
  · intro d _ hd
    have hn : ¬Face p a b d := fun h' => hd (h'.unique hg h)
    simp [term,hn]
  · simp

theorem bill_empty (h : ¬∃ c, Face p a b c) : bill p a b = flag (Rim p a b) := by
  push Not at h
  simp [bill,term,h]

theorem boundary_bill (hg : Generic p) (hs : Spaced p) (h : Rim p a b)
    (hr : ¬ Rim p b a) : bill p a b ≤ cost p a b := by
  obtain ⟨c,hc⟩ := h.next hg hr
  rw [bill_of_face hg hc]
  simp only [cost,flag,h,↓reduceIte,one_mul]
  linarith [(weight_range (hs _ _ h.1) (p c)).1]

theorem balance (hg : Generic p) (hs : Spaced p) (a b : I) :
    bill p a b + bill p b a ≤ cost p a b + cost p b a := by
  have hf : flux (p a) (p b) + flux (p b) (p a) = 0 := by unfold flux; ring
  by_cases ha : Rim p a b
  · have hb : ¬∃ c, Face p b a c := fun ⟨_,h⟩ => h.not_rim ha
    rw [bill_empty hb]
    by_cases hd : Rim p b a
    · have hc : ¬∃ c, Face p a b c := fun ⟨_,h⟩ => h.not_rim hd
      rw [bill_empty hc]
      simp only [cost,flag,ha,hd,↓reduceIte,one_mul]
      linarith [len_ge (hs _ _ ha.1),len_ge (hs _ _ hd.1)]
    · simpa [cost,flag,hd] using boundary_bill hg hs ha hd
  by_cases hb : Rim p b a
  · have hc : ¬∃ c, Face p a b c := fun ⟨_,h⟩ => h.not_rim hb
    rw [bill_empty hc]
    simpa [cost,flag,ha] using boundary_bill hg hs hb ha
  by_cases h : ∃ c, Face p a b c
  · obtain ⟨c,h⟩ := h
    obtain ⟨d,h'⟩ := h.partner ha
    rw [bill_of_face hg h,bill_of_face hg h']
    simp only [cost,flag,ha,hb,↓reduceIte,zero_mul]
    linarith [paired (hs _ _ h.ne) h h']
  have h' : ¬∃ c, Face p b a c := fun ⟨_,hc⟩ => h (hc.partner hb)
  rw [bill_empty h,bill_empty h']
  simp [cost,flag,ha,hb]

theorem swap (f : I → I → ℝ) :
    (∑ a, ∑ b, (f a b + f b a)) = 2 * ∑ a, ∑ b, f a b := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => f b a)]
  ring

theorem cyclic_sum (f : I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, (f a b c + f b c a + f c a b)) = 3 * ∑ a, ∑ b, ∑ c, f a b c := by
  have h (g : I → I → I → ℝ) : (∑ a, ∑ b, ∑ c, g b c a) = ∑ a, ∑ b, ∑ c, g a b c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib]
  rw [h (fun a b c => f b c a),h f]
  ring

theorem accounting (hg : Generic p) (hs : Spaced p) :
    (∑ a, ∑ b, ((∑ c, mid p a b c) + flag (Rim p a b))) ≤ ∑ a, ∑ b, cost p a b := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) fun c _ => cycle hg hs a b c
  rw [cyclic_sum,cyclic_sum] at h
  have h' := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => balance hg hs a b
  rw [swap,swap] at h'
  simp only [bill,Finset.sum_add_distrib] at h' ⊢
  linarith

end
end TrianglePacking.Oler
