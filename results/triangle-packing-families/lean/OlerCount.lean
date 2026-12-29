import OlerPivot

namespace TrianglePacking.Oler
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {p : I → Pt}

theorem count_one (r : I → Prop) (t : I → I → Prop)
    (h : (∃ i, r i) ∨ ∃ i j, t i j) :
    1 ≤ (∑ i, flag (r i)) + ∑ i, ∑ j, flag (t i j) := by
  have hb (k : I → Prop) (h : ∃ i, k i) : 1 ≤ ∑ i, flag (k i) := by
    obtain ⟨i,hi⟩ := h
    have h' := Finset.single_le_sum (f := fun j => flag (k j))
      (fun _ _ => flag_nonneg _) (Finset.mem_univ i)
    simpa only [flag,hi,↓reduceIte] using h'
  rcases h with h | ⟨i,h⟩
  · exact le_add_of_le_of_nonneg (hb r h) (by apply Finset.sum_nonneg; intros; apply Finset.sum_nonneg; intros; exact flag_nonneg _)
  · have hv : (∑ j, flag (t i j)) ≤ ∑ i, ∑ j, flag (t i j) :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _) (Finset.mem_univ i)
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => flag_nonneg _) ((hb _ h).trans hv)

def score (p : I → Pt) (a : I) :=
  (∑ b, ∑ c, mid p a b c) +
  (∑ b, flag ((p a).1 < (p b).1 ∧ Rim p b a)) +
  ∑ b, flag ((p a).1 < (p b).1 ∧ Rim p a b)

theorem score_two (hg : Generic p) (a : I) (hr : ∃ b, (p a).1 < (p b).1) :
    2 ≤ score p a := by
  let f := fun b c => (p a).1 < (p b).1 ∧ (p c).1 < (p a).1 ∧ Face p a b c
  let g := fun b c => (p a).1 < (p b).1 ∧ (p c).1 < (p a).1 ∧ Face p a c b
  have hf := count_one (fun b => (p a).1 < (p b).1 ∧ Rim p b a) f (pivot hg hr)
  have hg' := count_one (fun b => (p a).1 < (p b).1 ∧ Rim p a b) g (pivot' hg hr)
  rw [Finset.sum_comm (f := fun b c => flag (g b c))] at hg'
  have he (b c : I) : mid p a b c = flag (f b c) + flag (g c b) := by
    unfold mid flag f g
    split_ifs <;> first | norm_num; done | exfalso; grind
  unfold score
  simp only [he,Finset.sum_add_distrib]
  linarith

theorem score_total (hg : Generic p) :
    ∑ a, score p a = ∑ a, ∑ b, ((∑ c, mid p a b c) + flag (Rim p a b)) := by
  have he (a b : I) : flag (Rim p a b) =
      flag ((p b).1 < (p a).1 ∧ Rim p a b) + flag ((p a).1 < (p b).1 ∧ Rim p a b) := by
    by_cases h : Rim p a b
    · rcases lt_or_gt_of_ne (hg.xs _ _ h.1) with h' | h' <;>
        simp [flag,h,h',not_lt.mpr h'.le]
    · simp [flag,h]
  simp only [score,he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => flag ((p a).1 < (p b).1 ∧ Rim p b a))]
  ring

theorem point_count (hg : Generic p) (hs : Spaced p) :
    2*(Fintype.card I : ℝ)-2 ≤ ∑ a, ∑ b, cost p a b := by
  refine le_trans ?_ (accounting hg hs)
  rw [← score_total hg]
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image (fun i => (p i).1) Finset.univ_nonempty
    have hb (a : I) : 2-(if a = z then (2 : ℝ) else 0) ≤ score p a := by
      by_cases ha : a = z
      · simp only [ha,↓reduceIte,sub_self]
        unfold score mid
        exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          flag_nonneg _) (Finset.sum_nonneg fun _ _ => flag_nonneg _))
          (Finset.sum_nonneg fun _ _ => flag_nonneg _)
      simp only [ha,↓reduceIte,sub_zero]
      exact score_two hg a ⟨z,lt_of_le_of_ne (hz a (Finset.mem_univ _)) (hg.xs _ _ ha)⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a)
    simpa [Finset.sum_sub_distrib,mul_comm] using hh

end
end TrianglePacking.Oler
