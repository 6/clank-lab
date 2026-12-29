import OlerCount

/-! The projections of the forward hull edges have disjoint interiors.
Sum a monotone potential on those intervals by removing the leftmost. -/
namespace TrianglePacking.Oler
noncomputable section
open scoped Classical

theorem intervals {E : Type} (l r : E → ℝ) (s : Finset E)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (hu : ∀ i ∈ s, l i < r i) (b : ℝ) (hb : ∀ i ∈ s, r i ≤ b)
    (a : ℝ) (ha : ∀ i ∈ s, a ≤ l i) (hab : a ≤ b) :
    ∑ i ∈ s, (r i-l i) ≤ b-a := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h]
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image l h
    have hr (y : E) (hy : y ∈ s.erase x) : r x ≤ l y := by
      obtain ⟨hn,hy'⟩ := Finset.mem_erase.mp hy
      exact (hs x hx y hy' hn.symm).resolve_right (not_le.mpr ((hmin y hy').trans_lt (hu y hy')))
    have sub := Finset.erase_subset x s
    have hi := ih (s.erase x) (Finset.erase_ssubset hx)
      (fun i hi j hj => hs _ (sub hi) _ (sub hj)) (fun i hi => hu _ (sub hi))
      (fun i hi => hb _ (sub hi)) (r x) hr (hb x hx)
    rw [← Finset.add_sum_erase _ _ hx]
    linarith [ha x hx]

/-- Affine identity in one coordinate. -/
def Axis (u : Pt → ℝ) :=
  ∀ a b c d, (u d-u c)*area a b c + (u b-u c)*area c d a + (u c-u a)*area c d b = 0

theorem Axis.rev {u : Pt → ℝ} (h : Axis u) (S : ℝ) : Axis (fun a => S-u a) := by
  intro a b c d
  linarith only [h a b c d]

variable {I : Type} {p : I → Pt} {a b c d : I} {u : Pt → ℝ}

theorem separate (hg : Generic p) (hu : Axis u)
    (h : Rim p a b) (k : Rim p c d)
    (_hab : u (p a) < u (p b)) (hcd : u (p c) < u (p d))
    (hac : u (p a) ≤ u (p c)) (hcb : u (p c) < u (p b)) :
    a = c ∧ b = d := by
  have h1 := hu (p a) (p b) (p c) (p d)
  have hn : b ≠ c := by rintro rfl; linarith
  have he : a = c := by
    by_contra hne
    have hp := (h.2 c).lt_of_ne (hg.line _ _ _ h.1 hne hn).symm
    linarith only [h1,mul_pos (sub_pos.mpr hcd) hp,
      mul_nonneg (sub_pos.mpr hcb).le (k.2 a),mul_nonneg (sub_nonneg.mpr hac) (k.2 b)]
  subst c
  refine ⟨rfl,?_⟩
  by_contra hn'
  have hh := k.2 b
  rw [area_rot,area_flip,area_rot,area_rot] at hh
  apply hg.line _ _ _ h.1 k.1 hn'
  linarith [h.2 d]

variable [Fintype I]

def variation (p : I → Pt) (v : Pt → ℝ) :=
  ∑ a, ∑ b, flag (Rim p a b)*max (v (p b)-v (p a)) 0

theorem projection (hg : Generic p) (hu : Axis u) {v : Pt → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ a, 0 ≤ v (p a) ∧ v (p a) ≤ B)
    (hm : ∀ a b, u (p a) ≤ u (p b) → v (p a) ≤ v (p b)) :
    variation p v ≤ B := by
  let s := Finset.univ.filter fun z : I × I => Rim p z.1 z.2 ∧ v (p z.1) < v (p z.2)
  let l := fun z : I × I => v (p z.1)
  let r := fun z : I × I => v (p z.2)
  have he : variation p v = ∑ z ∈ s, (r z - l z) := by
    unfold s
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : Rim p a b
    · rcases lt_or_ge (v (p a)) (v (p b)) with h' | h'
      · simp [flag,h,h',l,r,max_eq_left (sub_nonneg.mpr h'.le)]
      · simp [flag,h,not_lt.mpr h',max_eq_right (sub_nonpos.mpr h')]
    · simp [flag,h]
  rw [he,← sub_zero B]
  refine intervals l r s ?_ (fun i hi => (Finset.mem_filter.mp hi).2.2) _
    (fun _ _ => (hv _).2) _ (fun _ _ => (hv _).1) hB
  rintro ⟨a,b⟩ h ⟨c,d⟩ k hn
  obtain ⟨h,h'⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨k,k'⟩ := (Finset.mem_filter.mp k).2
  have hab := lt_of_not_ge (fun h => (not_le.mpr h') (hm b a h))
  have hcd := lt_of_not_ge (fun h => (not_le.mpr k') (hm d c h))
  rcases le_total (u (p a)) (u (p c)) with hac | hac
  · left
    apply hm
    by_contra! hcb
    exact hn (Prod.ext (separate hg hu h k hab hcd hac hcb).1
      (separate hg hu h k hab hcd hac hcb).2)
  · right
    apply hm
    by_contra! had
    exact hn.symm (Prod.ext (separate hg hu k h hcd hab hac had).1
      (separate hg hu k h hcd hab hac had).2)

end
end TrianglePacking.Oler
