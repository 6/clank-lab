/- The spoke anti-homomorphism and combing the internal factors to the left. -/
import Bands
namespace Spokes
noncomputable section
variable {G : Type} [Group G] (g : ℕ → G) (m : ℕ)

/-- The hub is m+1. Send unused labels to 1, so all identities hold on F. -/
def L (v : F) : G :=
  (FreeGroup.lift (fun i => if 1 ≤ i ∧ i ≤ m then (A g i (m+1))⁻¹ else 1) v)⁻¹

@[simp] theorem L_one : L g m 1 = 1 := by simp only [L, map_one, inv_one]
theorem L_mul (u v : F) : L g m (u*v) = L g m v * L g m u := by
  simp only [L, map_mul, mul_inv_rev]
theorem L_inv (u : F) : L g m u⁻¹ = (L g m u)⁻¹ := by simp only [L, map_inv]
theorem L_X (i : ℕ) : L g m (X i) = if 1 ≤ i ∧ i ≤ m then A g i (m+1) else 1 := by
  unfold L X
  rw [FreeGroup.lift_apply_of]
  split <;> simp

variable {g m} {i j n : ℕ}
theorem L_gen (hi : 1 ≤ i) (h : i ≤ m) : L g m (X i) = A g i (m+1) := by
  rw [L_X, ite_eq_left ⟨hi,h⟩]

theorem Art.L_S_gen (art : Art n g) (hm : m < n) (hi : 1 ≤ i) (h : i < m) (k : ℕ) :
    g i * L g m (X k) = L g m (S i (X k)) * g i := by
  rw [S_X]
  have a := art.adjacent hi (show i+1 < m+1 by omega) hm
  split
  next e =>
    subst k
    rw [L_gen hi h.le, L_gen (by omega) h]
    exact a.1
  next ne =>
    split
    next e =>
      subst k
      rw [L_mul, L_mul, L_inv, L_gen hi h.le, L_gen (by omega) h, ← mul_assoc]
      exact a.2
    next ne' =>
      rw [L_X]
      split
      next range =>
        rcases lt_or_gt_of_ne ne with l|r
        · exact (art.left_band range.1 l (by omega) hm).eq
        · exact (art.right_band hi (by omega) (by omega) hm).eq
      · simp

theorem Art.L_S (art : Art n g) (hm : m < n) (hi : 1 ≤ i) (h : i < m) (v : F) :
    g i * L g m v = L g m (S i v) * g i := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of k => exact art.L_S_gen hm hi h k
  | inv_of k ih =>
    rw [map_inv, L_inv, L_inv]
    apply mul_left_cancel (a := L g m (S i (FreeGroup.of k)))
    rw [← mul_assoc, ← ih]
    simp [mul_assoc]
  | mul u v x y =>
    rw [map_mul, L_mul, L_mul, ← mul_assoc, y, mul_assoc, x, mul_assoc]

theorem Art.L_A (art : Art n g) (hm : m < n) (hi : 1 ≤ i) (h : i < j) (hj : j ≤ m)
    (v : F) : A g i j * L g m v = L g m (T i j v) * A g i j := by
  induction j, h using Nat.le_induction generalizing v with
  | base =>
    rw [A_next, S_sq, mul_assoc, art.L_S hm hi hj, ← mul_assoc,
      art.L_S hm hi hj, mul_assoc]
  | succ j ij ih =>
    obtain ⟨u,rfl⟩ := S_onto j v
    have lj := art.L_S hm (by omega : 1 ≤ j) (by omega : j < m)
    rw [A_step _ (show i < j from ij), S_conj (show i < j from ij)]
    apply mul_right_cancel (b := g j)
    simp only [mul_assoc, inv_mul_cancel, mul_one, ← lj, inv_mul_cancel_left]
    rw [ih (by omega), ← mul_assoc, lj, mul_assoc]

theorem Art.slide (art : Art n g) (hm : m < n) {s} (lab : Labels m s) (v : F) :
    L g m v * val g (product s) = val g (product s) * L g m (back s v) := by
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h : 1 ≤ i ∧ i < j ∧ j ≤ m := lab (i,j) (by simp)
    rw [product_cons, ← mul_assoc, ih lab.cons.2.2, back_cons, mul_assoc,
      mul_assoc, art.L_A hm h.1 h.2.1 h.2.2, TB h.2.1]

theorem Art.comb_aux (art : Art n g) (hm : m < n) {s r} (lab : Labels (m+1) s)
    (hr : Labels m r) :
    val g (product s) * val g (product r) =
      val g (product (r ++ core m s)) * L g m (FreeGroup.mk (atSpokes m r s)) := by
  induction s generalizing r with
  | nil => simp [atSpokes]
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    have h : 1 ≤ i ∧ i < j ∧ j ≤ m+1 := lab (i,j) (by simp)
    rw [product_cons, core_cons, atSpokes]
    dsimp only
    by_cases a : j = m+1
    · subst j
      rw [ite_eq_right (by omega : ¬m+1 ≤ m), ite_eq_left rfl, mk_append, L_mul,
        mk_backward, ← mul_assoc, ← ih lab.cons.2.2 hr, mul_assoc _ (val g (product r)), ← art.slide hm hr, L_gen h.1 (by omega)]
      simp only [mul_assoc]
    · have b : j ≤ m := by omega
      have hr' : Labels m (r ++ [(i,j)]) := by
        intro e he
        rcases List.mem_append.mp he with l|l
        · exact hr _ l
        · obtain rfl := List.mem_singleton.mp l
          exact ⟨h.1,h.2.1,b⟩
      have eq : val g (product (r ++ [(i,j)])) = A g i j * val g (product r) := by
        simp only [product, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, val_append, A]
      rw [ite_eq_left b, ite_eq_right a, mul_assoc, ← eq, ih lab.cons.2.2 hr',
        List.append_assoc, List.singleton_append]

end
end Spokes
