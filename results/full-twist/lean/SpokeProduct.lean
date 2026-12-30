/- Recurrences for the product of transported spokes, including erasure of a label. -/
import Closing
namespace Spokes
noncomputable section
open FreeGroup (mk)

def U (m : ℕ) : Events → F
| [] => 1
| (i,j)::s => if j = m+1 then X i * U m s else B i j (U m s)

theorem mk_atSpokes (m : ℕ) (l s : Events) :
    mk (atSpokes m l s) = back l (U m s) := by
  induction s generalizing l with
  | nil => rw [atSpokes, mk_nil, U, map_one]
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [atSpokes, U]
    dsimp only
    split
    · rw [mk_append, mk_backward, ih, map_mul]
    · rw [ih, back_append, back_cons, back_nil]

theorem U_internal {m s} (lab : Labels m s) (r : Events) :
    U m (s ++ r) = back s (U m r) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h := lab.cons.2.1.2
    rw [List.cons_append, U, ite_eq_right (by omega : j ≠ m+1), back_cons, ih lab.cons.2.2]

theorem U_end {m s} (lab : Labels m s) (r : Events) : U m (r ++ s) = U m r := by
  induction r with
  | nil =>
    have f := U_internal lab []
    rw [List.append_nil, U, map_one] at f
    exact f
  | cons e r ih =>
    obtain ⟨i,j⟩ := e
    rw [List.cons_append, U, ih, U]

theorem project_U {k m s} (hk : k ≤ m) (hm : 1 ≤ m) (lab : Labels (m+1) s) :
    rename (up k) (U (m-1) (dropVertex k s)) = del k (U m s) := by
  induction s with
  | nil => simp [dropVertex,U]
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h : 1 ≤ i ∧ i < j ∧ j ≤ m+1 := lab (i,j) (by simp)
    specialize ih lab.cons.2.2
    rw [drop_cons, U]
    by_cases hp : j = m+1
    · subst j
      rw [ite_eq_left rfl, map_mul]
      split
      next a =>
        have eq : i = k := by omega
        rw [ih, eq, del_X, ite_eq_left rfl, one_mul]
      next a =>
        have ne : i ≠ k := by omega
        rw [U, ite_eq_left (show down k (m+1) = m-1+1 by unfold down; split <;> omega),
          map_mul, inc_X ne, ih]
    · rw [ite_eq_right hp, del_B]
      split
      · exact ih
      next a =>
        have ne : down k j ≠ m-1+1 := by unfold down; split <;> omega
        rw [U, ite_eq_right ne, rename_B (up_mono _), up_down (not_or.mp a).1,
          up_down (not_or.mp a).2, ih]

theorem rename_D_lo {k m} (h : m < k) : rename (up k) (D m) = D m := by
  apply (D_on _).fixed
  intro i hi
  rw [rename_X]
  exact congrArg X (ite_eq_left (hi.2.trans_lt h))

theorem del_D_lo {k m} (h : m < k) : del k (D m) = D m := by
  apply (D_on _).fixed
  intro i hi
  rw [del_X, ite_eq_right (hi.2.trans_lt h).ne]

theorem project_D {k m} (hk : 1 ≤ k) (hm : k ≤ m) :
    rename (up k) (D (m-1)) = del k (D m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.add_sub_cancel, rename_D_lo (Nat.lt_succ_self _), D_succ, map_mul,
        del_X, ite_eq_left rfl, one_mul, del_D_lo (Nat.lt_succ_self _)]
  | succ m h ih =>
    rw [Nat.add_sub_cancel]
    have dm : D m = X m * D (m-1) := by
      cases m with
      | zero => omega
      | succ m => rw [D_succ, Nat.add_sub_cancel]
    rw [D_succ, map_mul, del_X, ite_eq_right (by omega : m+1 ≠ k), dm,
      map_mul, rename_X, ih, show up k m = m+1 by unfold up; split <;> omega, ← dm]

end
end Spokes
