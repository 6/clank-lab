/- Only the action of the full twist on the first generator is needed. -/
import ArtinAction
namespace Spokes
noncomputable section

theorem row_above {m k : ℕ} (h : m+1 < k) : row swap m (X k) = X k := by
  induction m with
  | zero => rw [row_zero]; rfl
  | succ m ih =>
    rw [row_succ, MulAut.mul_apply, ih (by omega), swap_apply]
    simp [S_X, show k ≠ m+1 by omega, show k ≠ m+1+1 by omega]

theorem delta_above {m k : ℕ} (h : m < k) : delta swap m (X k) = X k := by
  induction m with
  | zero => rw [delta_zero]; rfl
  | succ m ih =>
    rw [delta_succ, MulAut.mul_apply, row_above h, ih (by omega)]

theorem row_first (m : ℕ) : row swap m (X 1) = X (m+1) := by
  induction m with
  | zero => rw [row_zero]; rfl
  | succ m ih =>
    rw [row_succ, MulAut.mul_apply, ih, swap_apply, S_X, ite_eq_left rfl]

theorem delta_first (m : ℕ) : delta swap (m+1) (X 1) = X (m+1) := by
  rw [delta_succ, MulAut.mul_apply, row_first, delta_above (by omega)]

theorem delta_last (m : ℕ) :
    delta swap (m+1) (X (m+1)) = D (m+1) * X 1 * (D (m+1))⁻¹ := by
  induction m with
  | zero =>
    rw [delta_first, D_succ, D_zero]
    simp
  | succ m ih =>
    rw [delta_succ, row_succ, MulAut.mul_apply, MulAut.mul_apply, row_above (by omega),
      swap_apply, S_X, ite_eq_right (by omega : m+1+1 ≠ m+1), ite_eq_left rfl,
      map_mul, map_mul, map_inv, ih, delta_above (by omega), D_succ (m+1)]
    simp only [mul_inv_rev, mul_assoc]

theorem full_first {m : ℕ} {w} (hm : 1 ≤ m) (cy : Cyclic m w) (f : Full m) :
    go w (X 1) = D m * X 1 * (D m)⁻¹ := by
  cases m with
  | zero => omega
  | succ m =>
    have eq := (art_swap _).respects (f _ cy)
    rw [val_append] at eq
    rw [← swap_product cy.labels.ord, eq, MulAut.mul_apply, delta_first, delta_last]

theorem J_below {v m} (h : On (fun i => i < m) v) : J m v = X m * v * (X m)⁻¹ := by
  induction h with
  | one => simp
  | gen hi => simp [J_X, hi, hi.ne]
  | mul _ _ a b => simp [a,b,mul_assoc]
  | inv _ h => simp [h,mul_assoc]

theorem J_boundary {v m} (hm : 1 ≤ m) (h : On (InRange m) v) (avoid : v = del m v) :
    D m * v * (D m)⁻¹ = J m (D m * v * (D m)⁻¹) := by
  have below : On (fun i => i < m) v :=
    (h.without avoid).image (MonoidHom.id F) fun i hi => .gen (lt_of_le_of_ne hi.1.2 hi.2)
  cases m with
  | zero => omega
  | succ m =>
    have hd : On (fun i => i < m+1) (D m) :=
      (D_on _).image (MonoidHom.id F) fun i hi => .gen (Nat.lt_succ_of_le hi.2)
    rw [D_succ, map_mul, map_mul, map_inv, map_mul, J_below below, J_below hd]
    simp [J_X, mul_assoc]

theorem complement {m s r} (hm : 2 ≤ m) (cy : Cyclic m (s ++ r)) (full : Full m)
    (avoid : Avoid m (backward r 1)) : Good 1 m s := by
  have sl : Labels m s := fun e he => cy.labels e (List.mem_append_left _ he)
  have rl : Labels m r := fun e he => cy.labels e (List.mem_append_right _ he)
  have act := full_first (by omega) cy full
  rw [go_append] at act
  have eq := congrArg (back r) act
  rw [back_go rl.ord, map_mul, map_mul, map_inv, back_D rl] at eq
  rw [away_iff, mk_backward] at avoid
  rw [good_iff, ← Z_go sl.ord, eq, Z_J]
  exact J_boundary (by omega) ((On.gen ⟨le_rfl,by omega⟩).back rl) avoid

#print axioms complement

end
end Spokes
