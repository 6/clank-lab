/- The first spoke determines a coset on which deletion is injective. -/
import SpokeProduct
namespace Spokes
noncomputable section


theorem H_D_lo {k m} (h : m < k) : H k (D m) = D m := by
  apply (D_on _).fixed
  intro i hi
  rw [H_X, ite_eq_right (hi.2.trans_lt h).ne, ite_eq_right (not_lt_of_ge (hi.2.trans_lt h).le)]

theorem H_D {k m} (hk : 1 ≤ k) (hm : k ≤ m) : X k * H k (D m) = D m := by
  induction m, hm using Nat.le_induction with
  | base =>
    cases k with
    | zero => omega
    | succ k => simp [D_succ, H_X, H_D_lo (Nat.lt_succ_self k)]
  | succ m h ih =>
    have z : k < m+1 := by omega
    rw [D_succ, map_mul, H_X, ite_eq_right z.ne', ite_eq_left z]
    simp [mul_assoc, ih]

theorem H_tail {m i l r} (pairs : Pairs m)
    (cy : Cyclic (m+1) ([(i,m+1)] ++ l ++ r)) :
    back (core m l) (U m r) = H i (back (core m l) (U m r)) := by
  induction r generalizing l with
  | nil => simp [U]
  | cons e r ih =>
    obtain ⟨a,b⟩ := e
    have ab : 1 ≤ a ∧ a < b ∧ b ≤ m+1 := cy.labels (a,b) (by simp)
    specialize ih (l := l ++ [(a,b)]) (by simpa only [List.append_assoc,
      List.cons_append, List.nil_append] using cy)
    rw [core_append, core_cons, core_nil] at ih
    rw [U]
    by_cases hb : b = m+1
    · subst b
      rw [ite_eq_right (by omega : ¬m+1 ≤ m), List.append_nil] at ih
      have ii : 1 ≤ i ∧ i < m+1 ∧ m+1 ≤ m+1 := cy.labels (i,m+1) (by simp)
      have ne : i ≠ a := by
        intro eq
        subst a
        have nd := cy.1
        simp only [List.cons_append, List.nodup_cons] at nd
        exact nd.1 (by simp)
      have fr : Frame m i a l :=
        ⟨ii.1,by omega,ab.1,by omega,ne,Or.inl ⟨r,by simpa only [List.append_assoc,
          List.singleton_append] using cy⟩⟩
      have ok := pairs _ _ _ fr
      rw [good_iff, Z_H] at ok
      rw [ite_eq_left rfl, map_mul, map_mul]
      exact congrArg₂ (· * ·) ok ih
    · rw [ite_eq_left (by omega : b ≤ m), back_append, back_cons, back_nil] at ih
      rw [ite_eq_right hb]
      exact ih

theorem first_spoke {m w} (lab : Labels (m+1) w) (has : ∃ i, (i,m+1) ∈ w) :
    ∃ l i r, w = l ++ (i,m+1)::r ∧ Labels m l := by
  induction w with
  | nil => simp at has
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : b = m+1
    · exact ⟨[],a,s,by simp [h],by simp [Labels]⟩
    obtain ⟨j,mem⟩ := has
    have js : (j,m+1) ∈ s := by simpa [Ne.symm h] using mem
    obtain ⟨l,i,r,eq,hl⟩ := ih lab.cons.2.2 ⟨j,js⟩
    refine ⟨(a,b)::l,i,r,by simp [eq],?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|e
    · have ab : 1 ≤ a ∧ a < b ∧ b ≤ m+1 := lab (a,b) (by simp)
      exact ⟨ab.1,ab.2.1,by dsimp; omega⟩
    · exact hl _ e

theorem coset_of_cuts
    (rot : ∀ {n l r}, Cyclic n (l ++ r) → Cyclic n (r ++ l))
    (cut : ∀ {m w i}, 1 ≤ i → i ≤ m → Cyclic (m+1) w → Cyclic m (dropVertex i w))
    {m} (hm : 1 ≤ m) (pairs : Pairs m) (prev : Boundary (m-1)) : Boundary m := by
  intro w cy
  obtain ⟨l,i,r,rfl,lab⟩ := first_spoke cy.labels ⟨1,(cy.2.1 _ _).mpr ⟨le_rfl,by omega,le_rfl⟩⟩
  have start := rot cy
  rw [List.cons_append] at start
  have hi : 1 ≤ i ∧ i < m+1 ∧ m+1 ≤ m+1 := start.labels (i,m+1) (by simp)
  have sm := cut hi.1 (by omega) start
  have eq : m-1+1 = m := by omega
  have pr := prev _ (eq.symm ▸ sm : Cyclic (m-1+1) (dropVertex i ((i,m+1)::(r++l))))
  rw [free_iff, mk_atSpokes, back_nil] at pr
  have erased := project_U (k := i) (by omega) hm start.labels
  rw [pr, project_D hi.1 (by omega)] at erased
  have tail := H_tail (i := i) (l := []) (r := r++l) pairs start
  rw [core_nil, back_nil] at tail
  have prod : U m ((i,m+1)::(r++l)) = D m := by
    have a := congrArg (H i) erased
    rw [H_del, H_del, U, ite_eq_left rfl, map_mul, H_X, ite_eq_left rfl, one_mul, ← tail] at a
    rw [U, ite_eq_left rfl, ← a]
    exact H_D hi.1 (by omega)
  rw [free_iff, mk_atSpokes, back_nil, U_internal lab]
  rw [← List.cons_append, U_end lab] at prod
  rw [prod, back_D lab]

#print axioms coset_of_cuts

end
end Spokes
