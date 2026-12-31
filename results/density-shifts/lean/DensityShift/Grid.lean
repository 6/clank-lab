import DensityShift.Switch
import DensityShift.Lattice

/-!
# All switches together
-/

namespace DensityShift

open Finset

lemma rows_nonneg (m Y y : ℤ) : 0 ≤ rows m Y y := by unfold rows; split_ifs <;> norm_num

lemma rows_le {m : ℤ} (hm : 0 < m) (Y y : ℤ) : rows m Y y ≤ 1 := by
  unfold rows; split_ifs <;> omega

lemma rows_ne {m Y y : ℤ} (h : rows m Y y ≠ 0) : y = Y ∨ y = Y + m ∨ y = Y + 2 * m := by
  unfold rows at h; by_contra hc; push Not at hc; simp [hc] at h

lemma sw_nonneg (m L X Y : ℤ) (β : Bool) (x y : ℤ) : 0 ≤ sw m L X Y β x y := by
  have := rows_nonneg m Y y; have := rows_nonneg m (Y + L) y
  unfold sw; split_ifs <;> omega

lemma sw_le {m : ℤ} (hm : 0 < m) (L X Y : ℤ) (β : Bool) (x y : ℤ) : sw m L X Y β x y ≤ 1 := by
  have := rows_le hm Y y; have := rows_le hm (Y + L) y
  unfold sw; split_ifs <;> omega

/-- The cells of a switch. -/
lemma sw_ne {m L X Y : ℤ} {β : Bool} {x y : ℤ} (h : sw m L X Y β x y ≠ 0) :
    ∃ t : ℤ, (t = 0 ∨ t = m ∨ t = 2 * m) ∧
      ((x = X ∧ y = Y + (if β then 0 else L) + t) ∨
       (x = X + 1 ∧ y = Y + (if β then L else 0) + t)) := by
  unfold sw at h
  by_cases h1 : x = X
  · have h2 : ¬ x = X + 1 := by omega
    cases β
    · simp only [h1, h2] at h; simp at h
      rcases rows_ne h with h | h | h
      · exact ⟨0, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
      · exact ⟨m, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
      · exact ⟨2 * m, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
    · simp only [h1, h2] at h; simp at h
      rcases rows_ne h with h | h | h
      · exact ⟨0, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
      · exact ⟨m, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
      · exact ⟨2 * m, by simp, Or.inl ⟨h1, by simp; omega⟩⟩
  · by_cases h2 : x = X + 1
    · cases β
      · simp only [h1, h2] at h; simp at h
        rcases rows_ne h with h | h | h
        · exact ⟨0, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
        · exact ⟨m, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
        · exact ⟨2 * m, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
      · simp only [h1, h2] at h; simp at h
        rcases rows_ne h with h | h | h
        · exact ⟨0, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
        · exact ⟨m, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
        · exact ⟨2 * m, by simp, Or.inr ⟨h2, by simp; omega⟩⟩
    · simp [h1, h2] at h

lemma sw_sep {m L X Y : ℤ} {β : Bool} {x y x' y' : ℤ} (hm : 0 < m) (hL : 8 * m ≤ L)
    (h : sw m L X Y β x y ≠ 0) (h' : sw m L X Y β x' y' ≠ 0) (hy : |y - y'| < m) :
    x = x' ∧ y = y' := by
  obtain ⟨t, ht, h⟩ := sw_ne h
  obtain ⟨t', ht', h'⟩ := sw_ne h'
  rw [abs_lt] at hy
  cases β <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h h' <;> omega

/-- The points of all the switches, in states `β`. -/
def SW (m L : ℤ) {n : ℕ} (β : Fin n × Fin n → Bool) (x y : ℤ) : ℤ :=
  ∑ i, sw m L (gX L i) (gY L i) (β i) x y

section

variable {m L : ℤ} {n : ℕ} (hm : 0 < m) (hL : 8 * m ≤ L) (β : Fin n × Fin n → Bool)

lemma SW_nonneg (m L : ℤ) (β : Fin n × Fin n → Bool) (x y : ℤ) : 0 ≤ SW m L β x y :=
  sum_nonneg fun _ _ => sw_nonneg _ _ _ _ _ _ _

lemma SW_ne {β : Fin n × Fin n → Bool} {x y : ℤ} (h : SW m L β x y ≠ 0) :
    ∃ i, sw m L (gX L i) (gY L i) (β i) x y ≠ 0 := by
  by_contra hc; push Not at hc; exact h (sum_eq_zero fun i _ => hc i)

lemma sw_box {X Y : ℤ} {b : Bool} {x y : ℤ} (hm : 0 < m) (hL : 8 * m ≤ L)
    (h : sw m L X Y b x y ≠ 0) :
    X ≤ x ∧ x ≤ X + 1 ∧ Y ≤ y ∧ y ≤ Y + L + 2 * m := by
  obtain ⟨t, ht, h⟩ := sw_ne h
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> omega

include hm hL

lemma sw_grid_eq {i j : Fin n × Fin n} {b b' : Bool} {x y x' y' : ℤ}
    (h : sw m L (gX L i) (gY L i) b x y ≠ 0) (h' : sw m L (gX L j) (gY L j) b' x' y' ≠ 0)
    (hx : |x - x'| < m) (hy : |y - y'| < m) : i = j := by
  have h1 := sw_box hm hL h
  have h2 := sw_box hm hL h'
  rw [abs_lt] at hx hy
  refine grid_eq (L := L) (by omega) ?_ ?_ <;> rw [abs_le] <;> constructor <;> omega

lemma SW_le (x y : ℤ) : SW m L β x y ≤ 1 :=
  sum_unique_le (by norm_num) (fun i => sw_le hm _ _ _ _ _ _) fun i j hi hj =>
    sw_grid_eq hm hL hi hj (by simpa using hm) (by simpa using hm)

lemma SW_sep {x y x' y' : ℤ} (h : SW m L β x y ≠ 0) (h' : SW m L β x' y' ≠ 0)
    (hx : |x - x'| < m) (hy : |y - y'| < m) : x = x' ∧ y = y' := by
  obtain ⟨i, hi⟩ := SW_ne h
  obtain ⟨j, hj⟩ := SW_ne h'
  obtain rfl := sw_grid_eq hm hL hi hj hx hy
  exact sw_sep hm hL hi hj hy

lemma SW_range {w : ℤ} (hw : 4 * L * n + 4 * L ≤ w) {x y : ℤ} (h : SW m L β x y ≠ 0) :
    L ≤ x ∧ x + L ≤ w ∧ L ≤ y ∧ y + L ≤ w := by
  obtain ⟨i, hi⟩ := SW_ne h
  have h1 := sw_box hm hL hi
  have h2 := grid_range (L := L) (by omega) hw hL hm i
  omega

end

/-! ### Few switch points per line -/

lemma count_gY {L : ℤ} (hL : 0 < L) {n ρ : ℕ} (hn : (n : ℤ) ≤ ρ * L) (z : ℤ) :
    ∑ i : Fin n × Fin n, (if gY L i = z then (1 : ℤ) else 0) ≤ ρ + 1 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h1 : ((univ : Finset (Fin n × Fin n)).filter (fun i => gY L i = z)).card ≤
      ((Ico (0 : ℤ) n).filter (fun x => x ≡ z [ZMOD L])).card := by
    refine card_le_card_of_injOn (fun i => (i.1.1 : ℤ)) ?_ ?_
    · intro i hi
      have hi := (mem_filter.1 hi).2
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by have := i.1.2; omega⟩, ?_⟩
      rw [← hi]; unfold gY
      have : (4 * L * (i.2.1 + 1) + (i.1.1 : ℤ) % L) ≡ (i.1.1 : ℤ) [ZMOD L] := by
        unfold Int.ModEq
        rw [show 4 * L * ((i.2.1 : ℤ) + 1) + (i.1.1 : ℤ) % L =
          (i.1.1 : ℤ) % L + L * (4 * (i.2.1 + 1)) by ring, Int.add_mul_emod_self_left, Int.emod_emod]
      exact this.symm
    · intro i hi j hj hij
      have hi := (mem_filter.1 hi).2
      have hj := (mem_filter.1 hj).2
      simp only at hij
      unfold gY at hi hj
      rw [hij, ← hj] at hi
      have : 4 * L * ((i.2.1 : ℤ) + 1) = 4 * L * (j.2.1 + 1) := by linarith
      have := mul_left_cancel₀ (by omega : 4 * L ≠ 0) this
      ext <;> omega
  have h2 := card_modEq_le (E := L) (a := 0) (b := n) (c := z) hL (by omega)
  have h3 : L * (((Ico (0 : ℤ) n).filter (fun x => x ≡ z [ZMOD L])).card : ℤ) ≤ L * (ρ + 1) := by
    linarith
  have h4 := le_of_mul_le_mul_left h3 hL
  have h5 : (((univ : Finset (Fin n × Fin n)).filter (fun i => gY L i = z)).card : ℤ) ≤
      ((Ico (0 : ℤ) n).filter (fun x => x ≡ z [ZMOD L])).card := by exact_mod_cast h1
  linarith

lemma count_gX {L : ℤ} (hL : 0 < L) {n ρ : ℕ} (hn : (n : ℤ) ≤ ρ * L) (z : ℤ) :
    ∑ i : Fin n × Fin n, (if gX L i = z then (1 : ℤ) else 0) ≤ ρ + 1 := by
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
  exact count_gY hL hn z

lemma sum_ind_le (f c u u' : ℤ) (hf : 0 ≤ f) :
    ∑ x ∈ Ico u u', (if x = c then f else 0) ≤ f := by
  rw [Finset.sum_ite_eq']; split_ifs <;> omega

/-- At most `6(ρ+1)` switch points in a row, whatever the states. -/
lemma SW_row {m L : ℤ} (hL : 0 < L) {n ρ : ℕ} (hn : (n : ℤ) ≤ ρ * L)
    (β : Fin n × Fin n → Bool) (u u' y : ℤ) : ∑ x ∈ Ico u u', SW m L β x y ≤ 6 * (ρ + 1) := by
  unfold SW
  rw [sum_comm]
  have h1 : ∀ i : Fin n × Fin n, ∑ x ∈ Ico u u', sw m L (gX L i) (gY L i) (β i) x y ≤
      (if gY L i = y then 1 else 0) + (if gY L i = y - m then 1 else 0) +
      (if gY L i = y - 2 * m then 1 else 0) + ((if gY L i = y - L then 1 else 0) +
      (if gY L i = y - L - m then 1 else 0) + (if gY L i = y - L - 2 * m then 1 else 0)) := by
    intro i
    have a1 : rows m (gY L i) y = (if gY L i = y then 1 else 0) +
        (if gY L i = y - m then 1 else 0) + (if gY L i = y - 2 * m then 1 else 0) := by
      unfold rows
      congr 1; congr 1
      all_goals exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
    have a2 : rows m (gY L i + L) y = (if gY L i = y - L then 1 else 0) +
        (if gY L i = y - L - m then 1 else 0) + (if gY L i = y - L - 2 * m then 1 else 0) := by
      unfold rows
      congr 1; congr 1
      all_goals exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
    rw [← a1, ← a2]
    have b1 := rows_nonneg m (gY L i) y
    have b2 := rows_nonneg m (gY L i + L) y
    unfold sw
    rw [sum_add_distrib]
    cases β i
    · have c1 := sum_ind_le (rows m (gY L i + L) y) (gX L i) u u' b2
      have c2 := sum_ind_le (rows m (gY L i) y) (gX L i + 1) u u' b1
      simp only [Bool.false_eq_true, ite_false]; omega
    · have c1 := sum_ind_le (rows m (gY L i + L) y) (gX L i + 1) u u' b2
      have c2 := sum_ind_le (rows m (gY L i) y) (gX L i) u u' b1
      simp only [ite_true]; omega
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp only [sum_add_distrib]
  have := count_gY hL hn y; have := count_gY hL hn (y - m); have := count_gY hL hn (y - 2 * m)
  have := count_gY hL hn (y - L); have := count_gY hL hn (y - L - m)
  have := count_gY hL hn (y - L - 2 * m)
  omega

lemma sum_rows_le (m Y u u' : ℤ) : ∑ y ∈ Ico u u', rows m Y y ≤ 3 := by
  unfold rows; simp only [sum_add_distrib]
  have := sum_ind_le 1 Y u u' (by norm_num)
  have := sum_ind_le 1 (Y + m) u u' (by norm_num)
  have := sum_ind_le 1 (Y + 2 * m) u u' (by norm_num)
  omega

/-- At most `6(ρ+1)` switch points in a column, whatever the states. -/
lemma SW_col {m L : ℤ} (hL : 0 < L) {n ρ : ℕ} (hn : (n : ℤ) ≤ ρ * L)
    (β : Fin n × Fin n → Bool) (u u' x : ℤ) : ∑ y ∈ Ico u u', SW m L β x y ≤ 6 * (ρ + 1) := by
  unfold SW
  rw [sum_comm]
  have h1 : ∀ i : Fin n × Fin n, ∑ y ∈ Ico u u', sw m L (gX L i) (gY L i) (β i) x y ≤
      3 * (if gX L i = x then 1 else 0) + 3 * (if gX L i = x - 1 then 1 else 0) := by
    intro i
    have e1 := sum_rows_le m (gY L i) u u'
    have e2 := sum_rows_le m (gY L i + L) u u'
    unfold sw
    by_cases h1 : x = gX L i
    · have h2 : ¬ x = gX L i + 1 := by omega
      have h3 : ¬ gX L i = x - 1 := by omega
      have h5 : ¬ x = x - 1 := by omega
      simp only [h2, h1.symm, ite_true]
      cases β i <;> simp [h5] <;> assumption
    · by_cases h2 : x = gX L i + 1
      · have h3 : ¬ gX L i = x := by omega
        have h4 : gX L i = x - 1 := by omega
        simp only [h1, h3, h2.symm, h4.symm, ite_true, ite_false, zero_add]
        cases β i <;> simp <;> assumption
      · have h3 : ¬ gX L i = x := by omega
        have h4 : ¬ gX L i = x - 1 := by omega
        simp [h1, h2, h3, h4]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have := count_gX hL hn x; have := count_gX hL hn (x - 1)
  omega

end DensityShift
