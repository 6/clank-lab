/- Telescope the descending product. The remaining premise concerns restriction of a circle. -/
import Combing
namespace Spokes
noncomputable section
variable {G : Type} [Group G] (g : ℕ → G)

theorem L_step {m v} (h : On (InRange m) v) :
    L g (m+1) v = g (m+1) * L g m v * (g (m+1))⁻¹ := by
  induction h with
  | one => simp
  | @gen i hi =>
    rw [L_gen hi.1 (Nat.le.step hi.2), L_gen hi.1 hi.2, A_step _ (Nat.lt_succ_of_le hi.2)]
  | mul _ _ x y => simp [L_mul, x,y,mul_assoc]
  | inv _ x => simp [L_inv, x,mul_assoc]

theorem L_D (m : ℕ) : L g m (D m) = row g m * rise g m := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    rw [D_succ, L_mul, L_step g (D_on m), L_gen (by omega) le_rfl, A_next, ih,
      row_succ, rise]
    simp [mul_assoc]

theorem Art.close {g : ℕ → G} {n m} (art : Art n g) (hm : m < n) :
    delta g m * delta g m * L g m (D m) = delta g (m+1) * delta g (m+1) := by
  have com : Commute (L g m (D m)) (delta g m) := by
    apply commute_delta
    intro i hi h
    have eq := art.L_S hm hi h (D m)
    rw [S_D hi h] at eq
    exact eq.symm
  rw [mul_assoc, ← com.eq, L_D, mul_assoc (row g m), ← mul_assoc, ← delta_succ,
    delta_rise art hm]

theorem comb_of_core (restriction : ∀ {m w}, Cyclic (m+1) w → Cyclic m (core m w))
    {m} (_ : 1 ≤ m) (full : Full m) (boundary : Boundary m) : Full (m+1) := by
  intro w cy
  apply art_all
  intro G _ g art
  have eq := art.comb_aux (Nat.lt_succ_self m) cy.labels (r := []) (by simp [Labels])
  rw [product_nil, mul_one, List.nil_append, free_iff.mp (boundary w cy),
    (art.smaller (Nat.le_succ m)).respects (full _ (restriction cy)), val_append] at eq
  rw [eq, val_append]
  exact art.close (Nat.lt_succ_self m)

#print axioms comb_of_core

end
end Spokes
