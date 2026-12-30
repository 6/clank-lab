/- Translate to the c = (1 2 ... n) dual lifts in increasing label order. -/
import Complete
namespace Spokes

def ascend (lo len : ℕ) : Word := (List.range' lo len).flatMap c
def dualSquare (e : Edge) : Word :=
  conj (ascend e.1 (e.2-e.1-1)) (c (e.2-1) ++ c (e.2-1))

theorem Cong.reverse {n v w} (h : Cong (Artin n) v w) :
    Cong (Artin n) v.reverse w.reverse := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ x y => exact x.trans y
  | ctxt l r h ih =>
    simpa only [List.reverse_append, List.append_assoc] using Cong.ctxt r.reverse l.reverse ih
  | cancel i s => cases s <;> exact .cancel i _
  | step h =>
    cases h with
    | far i j hi ij hj => exact .symm (.step (.far i j hi ij hj))
    | near i hi hn => exact .step (.near i hi hn)

theorem half_reverse (n : ℕ) : Cong (Artin n) (half n).reverse (half n) := by
  apply art_all
  intro G _ g art
  have revrow (m : ℕ) : val g (descend 1 m).reverse = rise g m := by
    induction m with
    | zero => exact val_nil _
    | succ m ih =>
      rw [descend_succ, Nat.add_comm 1, List.reverse_append, val_append, ih, rise]
      exact congrArg _ (val_c g (m+1))
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [half, List.reverse_append, val_append, revrow, ih (art.smaller (by omega))]
    exact (delta_rise art (by omega)).symm

theorem square_reverse {n i j : ℕ} (lo : 1 ≤ i) (ij : i < j) (hi : j ≤ n) :
    Cong (Artin n) (square (i,j)).reverse (dualSquare (i,j)) := by
  generalize eq : j-i-1 = len
  induction len using Nat.strong_induction_on generalizing i with
  | h len ih =>
    by_cases adj : j = i+1
    · subst j
      simp only [dualSquare, square, Nat.add_sub_cancel, Nat.add_sub_cancel_left,
        Nat.sub_self]
      exact .refl _
    have h : Cong (Artin n) (square (i,j))
        (revInv (c i) ++ square (i+1,j) ++ c i) := by
      apply art_all
      intro G _ g art
      rw [val_append, val_append, val_revInv, val_c, mul_assoc,
        eq_inv_mul_iff_mul_eq]
      exact (art.adjacent lo (by omega) hi).1
    apply h.reverse.trans
    have small := ih (j-(i+1)-1) (by omega) (i := i+1) (by omega) (by omega) rfl
    have asc : ascend i (j-i-1) = c i ++ ascend (i+1) (j-(i+1)-1) := by
      rw [show j-i-1=j-(i+1)-1+1 by omega]
      simp only [ascend, List.range'_succ, List.flatMap_cons]
    rw [List.reverse_append, List.reverse_append, ← List.append_assoc]
    apply (Cong.ctxt (c i) (revInv (c i)) small).trans
    simp only [dualSquare, asc, conj, revInv, List.reverse_append, List.map_append,
      List.append_assoc]
    exact .refl _

theorem Cong.join {n a b c d} (l : Cong (Artin n) a b) (r : Cong (Artin n) c d) :
    Cong (Artin n) (a ++ c) (b ++ d) := by
  apply (Cong.ctxt [] c l).trans
  rw [List.nil_append]
  simpa only [List.append_nil] using Cong.ctxt b [] r

theorem product_reverse {n w} (lab : Labels n w) :
    Cong (Artin n) (product w).reverse (w.flatMap dualSquare) := by
  induction w with
  | nil => exact .refl _
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨lo,ij,hi⟩ := lab (i,j) (by simp)
    simp only [product, List.reverse_cons, List.flatMap_append,
      List.reverse_append, List.flatMap_cons]
    exact (square_reverse lo ij hi).join (ih (fun e h => lab e (List.mem_cons_of_mem _ h)))

theorem increasing_full_twist (n : ℕ) (hn : 1 ≤ n) (w : Events) (h : Cyclic n w) :
    Cong (Artin n) (w.flatMap dualSquare) (half n ++ half n) := by
  apply (product_reverse h.labels).symm.trans
  apply (cyclic_full_twist n hn w h).reverse.trans
  rw [List.reverse_append]
  exact (half_reverse n).join (half_reverse n)

#print axioms increasing_full_twist

end Spokes
