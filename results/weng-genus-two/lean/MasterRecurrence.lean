module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass and marked-mass recurrences

The two recurrence coordinates use the positive ordered splits of `m`.
The dyadic majorant has exact small-rank bounds and a uniform tail bound.
The large-field bound only uses the stated estimate on the splitting weight.
-/

@[expose] public section

namespace WengGenusTwo.MasterRecurrence

open scoped BigOperators

abbrev parts (m : ℕ) : Finset ℕ := Finset.Ico 1 m

def weight (i j : ℕ) : ℚ := 14 * 8 ^ (min i j - 1) / 2 ^ (i * j)

structure Recurrence (t : ℕ → ℕ → ℚ) where
  mass : ℕ → ℚ
  marked : ℕ → ℚ
  mass_eq (m : ℕ) (hm : 1 ≤ m) : mass m = 1 + ∑ j ∈ parts m, t (m - j) j * mass j
  marked_eq (m : ℕ) (hm : 1 ≤ m) :
    marked m = ∑ j ∈ parts m, t (m - j) j * (mass j + marked j)

def step (t : ℕ → ℕ → ℚ) (m : ℕ) (xs : List (ℚ × ℚ)) : ℚ × ℚ :=
  let js := List.range' 1 (m - 1)
  (1 + (js.map fun j ↦ t (m - j) j * xs[j]!.1).sum,
   (js.map fun j ↦ t (m - j) j * (xs[j]!.1 + xs[j]!.2)).sum)

private theorem sum_parts (m : ℕ) (f : ℕ → ℚ) :
    ((List.range' 1 (m - 1)).map f).sum = ∑ j ∈ parts m, f j := by
  rfl

def rows (t : ℕ → ℕ → ℚ) : ℕ → List (ℚ × ℚ)
  | 0 => []
  | m + 1 => let xs := rows t m; xs ++ [step t m xs]

private theorem rows_length (t : ℕ → ℕ → ℚ) (m : ℕ) : (rows t m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rows, ih]

private theorem rows_get (t : ℕ → ℕ → ℚ) {j m : ℕ} (h : j < m) :
    (rows t m)[j]! = step t j (rows t j) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hj : j < m
      · rw [rows, List.getElem!_eq_getElem?_getD,
            List.getElem?_append_left (by simpa [rows_length] using hj)]
        exact (List.getElem!_eq_getElem?_getD.symm).trans (ih hj)
      · have hjm : j = m := by omega
        subst j
        rw [rows, List.getElem!_eq_getElem?_getD,
            List.getElem?_append_right (by simp [rows_length])]
        simp [rows_length]

/-- Compute both coordinates from a table containing each preceding rank once. -/
def fromWeight (t : ℕ → ℕ → ℚ) : Recurrence t where
  mass m := (step t m (rows t m)).1
  marked m := (step t m (rows t m)).2
  mass_eq m _ := by
    change 1 + ((List.range' 1 (m - 1)).map fun j ↦ t (m - j) j * (rows t m)[j]!.1).sum = _
    rw [sum_parts]
    apply congrArg (fun a : ℚ ↦ 1 + a)
    apply Finset.sum_congr rfl
    intro j hj
    rw [rows_get t (Finset.mem_Ico.mp hj).2]
  marked_eq m _ := by
    change ((List.range' 1 (m - 1)).map fun j ↦
      t (m - j) j * ((rows t m)[j]!.1 + (rows t m)[j]!.2)).sum = _
    rw [sum_parts]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rows_get t (Finset.mem_Ico.mp hj).2]

def F (m : ℕ) : ℚ := (fromWeight weight).mass m

def G (m : ℕ) : ℚ := (fromWeight weight).marked m

theorem frozen_controls : (F 1, G 1) = (1, 0) ∧ (F 2, G 2) = (8, 7) := by decide +kernel

theorem frozen_mutation_rejected : G 2 ≠ 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem frozen_table : ∀ m : Fin 27,
    (1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 11 → F m + G m ≤ 4096) ∧
    ((m : ℕ) = 12 → 12 * G m ≤ 1) ∧
    (13 ≤ (m : ℕ) → 32 * G m ≤ 1) := by decide +kernel

theorem frozen_total (m : ℕ) (h1 : 1 ≤ m) (h11 : m ≤ 11) : F m + G m ≤ 4096 :=
  (frozen_table ⟨m, by omega⟩).1 ⟨h1, h11⟩

theorem frozen_marked_twelve : 12 * G 12 ≤ 1 := (frozen_table ⟨12, by decide⟩).2.1 rfl

theorem frozen_marked_tail (m : ℕ) (h13 : 13 ≤ m) (h26 : m ≤ 26) : 32 * G m ≤ 1 :=
  (frozen_table ⟨m, by omega⟩).2.2 h13

namespace Recurrence

variable {t : ℕ → ℕ → ℚ} (R : Recurrence t)

theorem nonneg (ht : ∀ i j, 0 ≤ t i j) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ R.mass m ∧ 0 ≤ R.marked m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      have hp (j : ℕ) (hj : j ∈ parts m) : 0 ≤ R.mass j ∧ 0 ≤ R.marked j :=
        ih j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
      rw [R.mass_eq m hm, R.marked_eq m hm]
      constructor
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j hj ↦
          mul_nonneg (ht _ _) (hp j hj).1)
      · exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (ht _ _)
          (add_nonneg (hp j hj).1 (hp j hj).2)

/-- A bound on preceding total masses gives a bound on the next marked mass. -/
theorem marked_le_mul_sum (ht : ∀ i j, 0 ≤ t i j) (m : ℕ) (hm : 1 ≤ m) (B : ℚ)
    (hB : ∀ j ∈ parts m, R.mass j + R.marked j ≤ B) :
    R.marked m ≤ B * ∑ j ∈ parts m, t (m - j) j := by
  rw [R.marked_eq m hm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB j hj) (ht (m - j) j)

/-- Extend a total-mass bound from initial ranks using an upper bound on each later row sum. -/
theorem total_le (ht : ∀ i j, 0 ≤ t i j) (k : ℕ) (B S : ℚ) (hB : 0 ≤ B)
    (hbase : ∀ m, 1 ≤ m → m < k → R.mass m + R.marked m ≤ B)
    (hS : ∀ m, k ≤ m → (∑ j ∈ parts m, t (m - j) j) ≤ S)
    (hclose : 1 + 2 * B * S ≤ B) (m : ℕ) (hm : 1 ≤ m) : R.mass m + R.marked m ≤ B := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hk : m < k
      · exact hbase m hm hk
      · have hp (j : ℕ) (hj : j ∈ parts m) : R.mass j + R.marked j ≤ B :=
          ih j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
        have hmass : R.mass m ≤ 1 + B * ∑ j ∈ parts m, t (m - j) j := by
          rw [R.mass_eq m hm, Finset.mul_sum]
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro j hj
          have hp' := (R.nonneg ht j (Finset.mem_Ico.mp hj).1).2
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (by linarith [hp j hj]) (ht _ _)
        have hmarked := R.marked_le_mul_sum ht m hm B hp
        have hs := mul_le_mul_of_nonneg_left (hS m (by omega)) hB
        linarith

end Recurrence


theorem weight_nonneg (i j : ℕ) : 0 ≤ weight i j := by
  unfold weight
  positivity

theorem split_exponents (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    i * j = (i + j - 1) + (min i j - 1) * (max i j - 1) := by
  have hparts : (min i j - 1) * (max i j - 1) = (i - 1) * (j - 1) := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [hparts]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hsum : 1 + i + (1 + j) - 1 = 1 + i + j := by omega
  rw [hsum, show 1 + i - 1 = i by omega, show 1 + j - 1 = j by omega]
  ring

theorem weight_le (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : 8 ≤ i + j) :
    weight i j ≤ 14 / 2 ^ (i + j - 1) := by
  have hmax : 4 ≤ max i j := by omega
  have hexp : (i + j - 1) + 3 * (min i j - 1) ≤ i * j := by
    rw [split_exponents i j hi hj]
    apply Nat.add_le_add_left
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (min i j - 1) (show 3 ≤ max i j - 1 by omega)
  rw [weight, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (14 : ℚ) * 8 ^ (min i j - 1) * 2 ^ (i + j - 1)
        = 14 * 2 ^ ((i + j - 1) + 3 * (min i j - 1)) := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    _ ≤ 14 * 2 ^ (i * j) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hexp)
      (by norm_num)

private theorem sum_le_card_mul {f : ℕ → ℚ} {c : ℚ} (m : ℕ)
    (h : ∀ j ∈ parts m, f j ≤ c) : ∑ j ∈ parts m, f j ≤ ((m - 1 : ℕ) : ℚ) * c := by
  calc
    ∑ j ∈ parts m, f j ≤ ∑ _j ∈ parts m, c := Finset.sum_le_sum h
    _ = ((m - 1 : ℕ) : ℚ) * c := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

def powerRatio (q : ℚ) (k : ℕ) : ℚ := (k : ℚ) / q ^ k

private theorem powerRatio_succ {q : ℚ} (hq : 2 ≤ q) (k : ℕ) (hk : 1 ≤ k) :
    powerRatio q (k + 1) ≤ powerRatio q k := by
  have hq0 : 0 < q := by linarith
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hx : (k : ℚ) + 1 ≤ (k : ℚ) * q := by
    nlinarith [mul_nonneg (show 0 ≤ q - 2 by linarith) (show 0 ≤ (k : ℚ) by positivity)]
  rw [powerRatio, powerRatio, pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hq0 _) hq0)
    (pow_pos hq0 _), Nat.cast_succ]
  calc
    ((k : ℚ) + 1) * q ^ k ≤ ((k : ℚ) * q) * q ^ k :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (k : ℚ) * (q ^ k * q) := by ring

private theorem powerRatio_le {q : ℚ} (hq : 2 ≤ q) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    powerRatio q b ≤ powerRatio q a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (powerRatio_succ hq k (ha.trans hk)).trans ih

theorem weight_sum_le (m : ℕ) (hm : 8 ≤ m) :
    (∑ j ∈ parts m, weight (m - j) j) ≤ 14 * powerRatio 2 (m - 1) := by
  have hpoint j (hj : j ∈ parts m) : weight (m - j) j ≤ 14 / 2 ^ (m - 1) := by
    have hj' := Finset.mem_Ico.mp hj
    have h := weight_le (m - j) j (by omega) hj'.1 (by omega)
    rwa [Nat.sub_add_cancel hj'.2.le] at h
  convert sum_le_card_mul m hpoint using 1
  unfold powerRatio
  ring

theorem F_add_G_le (m : ℕ) (hm : 1 ≤ m) : F m + G m ≤ 4096 := by
  apply (fromWeight weight).total_le weight_nonneg 12 4096 (1/8)
  · norm_num
  · intro j hj1 hj12
    exact frozen_total j hj1 (by omega)
  · intro j hj12
    apply (weight_sum_le j (by omega)).trans
    have h := mul_le_mul_of_nonneg_left
      (powerRatio_le (q := 2) (by norm_num) (a := 11) (b := j-1) (by omega) (by omega))
      (show (0 : ℚ) ≤ 14 by norm_num)
    exact h.trans (show 14 * powerRatio 2 11 ≤ 1/8 by norm_num [powerRatio])
  · norm_num
  · exact hm

theorem G_bound (m : ℕ) (hm : 13 ≤ m) : 32 * G m ≤ 1 := by
  by_cases h26 : m ≤ 26
  · exact frozen_marked_tail m hm h26
  · have hmarked := (fromWeight weight).marked_le_mul_sum weight_nonneg m (by omega) 4096
      fun j hj ↦ F_add_G_le j (Finset.mem_Ico.mp hj).1
    have hsum := (weight_sum_le m (by omega)).trans (mul_le_mul_of_nonneg_left
      (powerRatio_le (q := 2) (by norm_num) (a := 26) (b := m-1) (by omega) (by omega))
      (show (0 : ℚ) ≤ 14 by norm_num))
    have hs : (4096 : ℚ) * ∑ j ∈ parts m, weight (m-j) j ≤ 4096 * (14 * powerRatio 2 26) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hG : G m ≤ 4096 * (14 * powerRatio 2 26) := hmarked.trans hs
    norm_num [powerRatio] at hG
    linarith

namespace Recurrence

variable {t : ℕ → ℕ → ℚ} (R : Recurrence t)

theorem compare_dyadic {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ i j, 0 ≤ t i j) (hbound : ∀ i j, 1 ≤ i → 1 ≤ j → t i j ≤ δ * weight i j)
    (m : ℕ) (hm : 1 ≤ m) : R.mass m ≤ F m ∧ R.marked m ≤ δ * G m := by
  have hb (i j : ℕ) : δ * weight i j ≤ weight i j := by
    simpa using mul_le_mul_of_nonneg_right hδ1 (weight_nonneg i j)
  induction m using Nat.strong_induction_on with
  | h m ih =>
      have hsmall (j : ℕ) (hj : j ∈ parts m) : R.mass j ≤ F j ∧ R.marked j ≤ δ * G j :=
        ih j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
      have hpoint (j : ℕ) (hj : j ∈ parts m) : t (m-j) j ≤ δ * weight (m-j) j := by
        have hj' := Finset.mem_Ico.mp hj
        exact hbound _ _ (by omega) hj'.1
      constructor
      · unfold F
        rw [R.mass_eq _ hm, (fromWeight weight).mass_eq _ hm]
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j hj
        exact (mul_le_mul_of_nonneg_right ((hpoint j hj).trans (hb _ _))
          (R.nonneg ht j (Finset.mem_Ico.mp hj).1).1).trans
          (mul_le_mul_of_nonneg_left (hsmall j hj).1 (weight_nonneg _ _))
      · unfold G
        rw [R.marked_eq _ hm, (fromWeight weight).marked_eq _ hm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hnonneg := R.nonneg ht j (Finset.mem_Ico.mp hj).1
        have hG : 0 ≤ G j := ((fromWeight weight).nonneg weight_nonneg j (Finset.mem_Ico.mp hj).1).2
        have hδG : δ * G j ≤ G j := by simpa using mul_le_mul_of_nonneg_right hδ1 hG
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (hpoint j hj) (add_nonneg hnonneg.1 hnonneg.2)).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (hsmall j hj).1 ((hsmall j hj).2.trans hδG))
            (mul_nonneg hδ0 (weight_nonneg _ _)))

/-- The dyadic kernel controls the marked mass at the break and all subsequent ranks. -/
theorem marked_bounds_small {q : ℚ} (hq : 2 ≤ q) (ht : ∀ i j, 0 ≤ t i j)
    (hbound : ∀ i j, 1 ≤ i → 1 ≤ j → t i j ≤ (2/q) * weight i j) :
    q * R.marked 12 ≤ 1/6 ∧ ∀ m, 13 ≤ m → q * R.marked m ≤ 1/16 := by
  have hq0 : 0 < q := by linarith
  have hcompare (m : ℕ) (hm : 1 ≤ m) : q * R.marked m ≤ 2 * G m := by
    have hδ0 : 0 ≤ 2/q := by positivity
    have hδ1 : 2/q ≤ 1 := (div_le_one hq0).2 hq
    have h := mul_le_mul_of_nonneg_left (R.compare_dyadic hδ0 hδ1 ht hbound m hm).2 hq0.le
    calc
      q * R.marked m ≤ q * ((2 / q) * G m) := h
      _ = 2 * G m := by field_simp
  constructor
  · linarith [hcompare 12 (by omega), frozen_marked_twelve]
  · intro m hm
    linarith [hcompare m (by omega), G_bound m hm]

private theorem large_weight_sum {q : ℚ} (hbound : ∀ m j, j ∈ parts m →
    t (m - j) j ≤ (8/3) / q ^ (m - 1)) (m : ℕ) :
    (∑ j ∈ parts m, t (m - j) j) ≤ (8/3) * powerRatio q (m - 1) := by
  convert sum_le_card_mul m (hbound m) using 1
  unfold powerRatio
  ring

/-- The large-field estimate only needs the direct bound on each splitting weight. -/
theorem marked_bound_large {q : ℚ} (hq : 64 ≤ q) (ht : ∀ i j, 0 ≤ t i j)
    (hbound : ∀ m j, j ∈ parts m → t (m - j) j ≤ (8/3) / q ^ (m - 1))
    (m : ℕ) (hm : 3 ≤ m) : q * R.marked m ≤ 3/32 := by
  have hq2 : 2 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hS (k : ℕ) (hk : 2 ≤ k) : (∑ j ∈ parts k, t (k - j) j) ≤ 1/24 := by
    apply (large_weight_sum hbound k).trans
    have h := mul_le_mul_of_nonneg_left
      (powerRatio_le hq2 (a := 1) (b := k-1) (by omega) (by omega)) (show (0 : ℚ) ≤ 8/3 by norm_num)
    apply h.trans
    norm_num [powerRatio]
    apply (div_le_iff₀ hq0).2
    linarith
  have htotal (k : ℕ) (hk : 1 ≤ k) : R.mass k + R.marked k ≤ 9/8 := by
    apply R.total_le ht 2 (9/8) (1/24) (by norm_num) _ hS (by norm_num) k hk
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst j
    rw [R.mass_eq 1 (by decide), R.marked_eq 1 (by decide)]
    norm_num [Finset.Ico_eq_empty (by decide : ¬ 1 < 1)]
  have hmarked := R.marked_le_mul_sum ht m (by omega) (9/8)
    fun j hj ↦ htotal j (Finset.mem_Ico.mp hj).1
  have hs := mul_le_mul_of_nonneg_left (large_weight_sum hbound m) (show (0 : ℚ) ≤ 9/8 by norm_num)
  have htmark : R.marked m ≤ 3 * powerRatio q (m - 1) := by
    have h := hmarked.trans hs
    linarith
  have hdecrease := mul_le_mul_of_nonneg_left
    (powerRatio_le hq2 (a := 2) (b := m-1) (by omega) (by omega)) (show (0 : ℚ) ≤ 3 by norm_num)
  calc
    q * R.marked m ≤ q * (3 * powerRatio q 2) :=
      mul_le_mul_of_nonneg_left (htmark.trans hdecrease) hq0.le
    _ = 6 / q := by
      norm_num [powerRatio]
      field_simp
      norm_num
    _ ≤ 3/32 := (div_le_iff₀ hq0).2 (by linarith)

end Recurrence

end WengGenusTwo.MasterRecurrence
