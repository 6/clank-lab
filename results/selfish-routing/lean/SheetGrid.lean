import Transfer
import Ticks

/-! A rectangle of consecutive coarse levels on the synchronized grid.
Both initial slopes are replaced independently of the background profile. -/
namespace Traffic.V2.Ticks
noncomputable section
open Curl Transfer

variable (T : Ticks) {n : ℕ} {x : Profile (T.grid n).m}
  {i j : Fin (T.grid n).m} {P Q L V : ℕ}
  (hx : (T.grid n).has x) (hij : i.val + 1 = j.val)
  (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hL : P + L ≤ T.L) (hV : Q + V ≤ T.L)

/-- Rows move the predecessor, columns move the charged site. Only the
closed rectangle through (L,V) is required to lie on the grid. -/
def sheet : Sheet (T.grid n) where
  i := i
  j := j
  adj := hij
  τ := T.τ
  ht := T.step_pos
  L := L
  V := V
  X a b := Function.update (Function.update x i (((P : ℝ) + a) * T.τ))
    j (((Q : ℝ) + b) * T.τ)
  up := by
    intro a b
    funext k
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    by_cases hi : k = i
    · subst k
      simp [Function.update_of_ne hne, bump]
      ring
    by_cases hj : k = j
    · subst k
      simp [bump, hi]
    simp [Function.update_of_ne hj, bump, hi]
  across := by
    intro a b
    funext k
    by_cases hj : k = j
    · subst k
      simp [bump]
      ring
    simp [bump, hj]
  on_grid := by
    intro a ha b hb k
    by_cases hj : k = j
    · subst k
      rw [Function.update_self, ← Nat.cast_add]
      exact T.level n (Q+b) (by omega) (by omega)
    rw [Function.update_of_ne hj]
    by_cases hi : k = i
    · subst k
      rw [Function.update_self, ← Nat.cast_add]
      exact T.level n (P+a) (by omega) (by omega)
    rw [Function.update_of_ne hi]
    exact hx k

local notation "S" => T.sheet hx hij hP hQ hL hV

@[simp] theorem sheet_i : (S).i = i := rfl
@[simp] theorem sheet_j : (S).j = j := rfl
@[simp] theorem sheet_τ : (S).τ = T.τ := rfl
@[simp] theorem sheet_L : (S).L = L := rfl
@[simp] theorem sheet_V : (S).V = V := rfl

theorem sheet_X (a b : ℕ) :
    (S).X a b = Function.update (Function.update x i (((P : ℝ) + a) * T.τ))
      j (((Q : ℝ) + b) * T.τ) := rfl

@[simp] theorem sheet_X_i (a b : ℕ) : (S).X a b i = ((P : ℝ) + a) * T.τ := by
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  rw [sheet_X, Function.update_of_ne hne, Function.update_self]

@[simp] theorem sheet_X_j (a b : ℕ) : (S).X a b j = ((Q : ℝ) + b) * T.τ := by
  rw [sheet_X, Function.update_self]

@[simp] theorem sheet_X_of_ne (a b : ℕ) {k : Fin (T.grid n).m}
    (hi : k ≠ i) (hj : k ≠ j) : (S).X a b k = x k := by
  rw [sheet_X, Function.update_of_ne hj, Function.update_of_ne hi]

@[simp] theorem sheet_p (a : ℕ) : (S).p a = ((P : ℝ) + a) * T.τ := by
  simp [Sheet.p]

@[simp] theorem sheet_q (b : ℕ) : (S).q b = ((Q : ℝ) + b) * T.τ := by
  simp [Sheet.q]

theorem sheet_log_lower {N : ℕ} (hN : N ≤ L) :
    Real.log ((((P : ℝ) + N + 1) * T.τ) / (((P : ℝ) + 1) * T.τ)) ≤ (S).H N := by
  have ht := T.step_pos
  rw [Real.log_div (by positivity) (by positivity)]
  simpa [add_mul] using (S).log_lower (N := N) hN

/-- The pin and step bounds put the first denominator at most 2r.
The last numerator need only reach δ/4. -/
theorem sheet_log_pin {N : ℕ} {δ r : ℝ} (hN : N ≤ L) (hd : 0 < δ)
    (hpin : (P : ℝ) * T.τ ≤ 3*r/2) (hstep : T.τ ≤ r/2)
    (hend : δ/4 ≤ ((P : ℝ) + N + 1) * T.τ) :
    Real.log (δ / (8*r)) ≤ (S).H N := by
  have ht := T.step_pos
  have hr : 0 < r := by linarith
  have hden : ((P : ℝ) + 1) * T.τ ≤ 2*r := by
    rw [add_mul, one_mul]
    linarith
  refine le_trans ?_ (T.sheet_log_lower hx hij hP hQ hL hV hN)
  apply Real.log_le_log (by positivity)
  calc
    δ / (8*r) = (δ/4) / (2*r) := by ring
    _ ≤ _ := div_le_div₀ (by positivity) hend (by positivity) hden

end
end Traffic.V2.Ticks

#print axioms Traffic.V2.Ticks.sheet
#print axioms Traffic.V2.Ticks.sheet_X
#print axioms Traffic.V2.Ticks.sheet_X_i
#print axioms Traffic.V2.Ticks.sheet_X_j
#print axioms Traffic.V2.Ticks.sheet_X_of_ne
#print axioms Traffic.V2.Ticks.sheet_p
#print axioms Traffic.V2.Ticks.sheet_q
#print axioms Traffic.V2.Ticks.sheet_log_lower
#print axioms Traffic.V2.Ticks.sheet_log_pin
