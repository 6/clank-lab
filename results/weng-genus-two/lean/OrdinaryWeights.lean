module

public import CompositionBounds
public import MasterRecurrence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary zeta factors and the splitting kernel

The arithmetic inputs are the two point counts, their elementary bounds,
the rank-one Weil inequalities, and positivity of the Jacobian order.
The estimates on the ordinary zeta function follow directly from its
quartic numerator at the rational arguments occurring in the mass formula.
-/

@[expose] public section

namespace WengGenusTwo.OrdinaryWeights

open scoped BigOperators
open CompositionBounds (edgeFactor kernel)

structure Inputs (q a b : ℚ) where
  q_ge : 2 ≤ q
  N₁ : ℕ
  N₂ : ℕ
  n1_eq : (N₁ : ℚ) = q + 1 + a
  n2_eq : (N₂ : ℚ) = q ^ 2 + 1 - a ^ 2 + 2 * b
  n1_le : (N₁ : ℚ) ≤ 2 * (q + 1)
  n2_le : (N₂ : ℚ) ≤ 2 * (q ^ 2 + 1)
  n1_le_n2 : N₁ ≤ N₂
  weil : CircleMargins q a b
  b_le : b ≤ 6 * q
  jac_pos : 0 < numerator q a b 1

def Z (q a b t : ℚ) : ℚ := numerator q a b t / ((1 - t) * (1 - q * t))

def w (q a b : ℚ) (j : ℕ) : ℚ :=
  numerator q a b 1 / (q * (q - 1)) *
    ∏ i ∈ Finset.Icc 2 j, Z q a b (q ^ i)⁻¹

namespace Inputs

variable {q a b : ℚ} (h : Inputs q a b)

include h in
private theorem q_pos : 0 < q := by linarith [h.q_ge]

include h in
private theorem a_le : a ≤ q + 1 := by linarith [h.n1_eq, h.n1_le]

include h in
private theorem a_ge : -(q + 1) ≤ a := by
  have hn : (0 : ℚ) ≤ h.N₁ := by positivity
  linarith [h.n1_eq]

include h in
private theorem inv_bounds (i : ℕ) (hi : 2 ≤ i) :
    0 < (q ^ i)⁻¹ ∧ (q ^ i)⁻¹ ≤ 1 / 4 ∧ q * (q ^ i)⁻¹ ≤ q⁻¹ := by
  have hp : 0 < q ^ i := pow_pos h.q_pos i
  have hai : q ^ 2 ≤ q ^ i := pow_le_pow_right₀ (by linarith [h.q_ge]) hi
  have h2 : (4 : ℚ) ≤ q ^ 2 := by
    calc
      _ = (2 : ℚ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h.q_ge 2
  refine ⟨inv_pos.mpr hp, ?_, ?_⟩
  · simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 4) (h2.trans hai)
  · have hpow := inv_anti₀ (pow_pos h.q_pos 2) hai
    calc
      _ ≤ q * (q ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hpow h.q_pos.le
      _ = _ := by field_simp

private theorem den_pos {q t : ℚ} (ht : t < 1) (hqt : q * t < 1) :
    0 < (1 - t) * (1 - q * t) := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hqt)

include h in
private theorem one_le_zeta_of_caps {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4)
    (hqt : q * t ≤ 1 / 2) : 1 ≤ Z q a b t := by
  rw [Z, le_div_iff₀ (den_pos (by linarith) (by linarith))]
  rw [one_mul]
  have hq := h.q_pos
  have hp : numerator q a b t - (1 - t) * (1 - q * t) =
      (h.N₁ : ℚ) * t + (b - q) * t ^ 2 + a * q * t ^ 3 + q ^ 2 * t ^ 4 := by
    rw [h.n1_eq]
    unfold numerator
    ring
  have hu : (q + 1) * t ≤ 3 / 4 := by nlinarith
  have hc := mul_le_mul_of_nonneg_right h.a_ge (mul_nonneg hq.le (pow_nonneg ht0 3))
  have h4 : 0 ≤ q ^ 2 * t ^ 4 := by positivity
  -- A zero first point count needs the Weil product inequality.
  by_cases hn : h.N₁ = 0
  · have ha : a = -(q + 1) := by
      have hcount := h.n1_eq
      simp [hn] at hcount
      linarith
    have hw := h.weil.2.2.2
    rw [ha] at hw
    have hsq : (4 * q) ^ 2 ≤ (b + 2 * q) ^ 2 := by
      nlinarith [mul_nonneg hq.le (sq_nonneg (q - 1))]
    have hb : 4 * q ≤ b + 2 * q := by
      by_contra! hh
      have hs : 0 < 4 * q + (b + 2 * q) :=
        add_pos_of_pos_of_nonneg (by positivity) h.weil.2.2.1
      nlinarith [mul_pos (sub_pos.mpr hh) hs]
    have hd := mul_le_mul_of_nonneg_right (show q ≤ b - q by linarith) (sq_nonneg t)
    have he := mul_le_mul_of_nonneg_right (show (q + 1) * t ≤ 1 by linarith)
      (mul_nonneg hq.le (sq_nonneg t))
    simp [hn] at hp
    nlinarith
  · -- A positive first point count controls the potentially negative quadratic term.
    have hn1 : (1 : ℚ) ≤ h.N₁ := by exact_mod_cast (show 1 ≤ h.N₁ by omega)
    have hn2 : (h.N₁ : ℚ) ≤ h.N₂ := by exact_mod_cast h.n1_le_n2
    have hn0 : (0 : ℚ) ≤ h.N₁ := by linarith
    have hrel : 2 * (b - q + q * (h.N₁ : ℚ)) =
        (h.N₂ : ℚ) - h.N₁ + ((h.N₁ : ℚ) ^ 2 - h.N₁) := by
      rw [h.n1_eq, h.n2_eq]
      ring
    have hb : -(q * (h.N₁ : ℚ)) ≤ b - q := by
      nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn1)]
    have hbt := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
    have hx := mul_le_mul hu hqt (mul_nonneg hq.le ht0) (by norm_num : (0 : ℚ) ≤ 3 / 4)
    have hy : (q + 1) * t * (q * t) ≤ 1 - q * t := by linarith
    have hz := mul_le_mul_of_nonneg_right hy ht0
    have htprod : 0 ≤ t * (1 - q * t) := mul_nonneg ht0 (by linarith)
    have hm := mul_le_mul_of_nonneg_right hn1 htprod
    nlinarith

include h in
private theorem zeta_le_of_caps {t x y : ℚ}
    (ht0 : 0 ≤ t) (ht : t ≤ x) (hqt : q * t ≤ y) (hx : x < 1) (hy : y < 1) :
    Z q a b t ≤ (1 + (x + y) + 6 * (x * y) + (x + y) * (x * y) + (x * y) ^ 2) /
      ((1 - x) * (1 - y)) := by
  have hx0 : 0 ≤ x := ht0.trans ht
  have hqt0 := mul_nonneg h.q_pos.le ht0
  have hy0 : 0 ≤ y := hqt0.trans hqt
  have hxy := mul_le_mul ht hqt hqt0 hx0
  have hlin : a * t ≤ x + y := by
    nlinarith [mul_le_mul_of_nonneg_right h.a_le ht0]
  have htwo : b * t ^ 2 ≤ 6 * (x * y) := by
    nlinarith [mul_le_mul_of_nonneg_right h.b_le (sq_nonneg t)]
  have hthree := mul_le_mul hlin hxy (mul_nonneg ht0 hqt0) (add_nonneg hx0 hy0)
  have hfour := mul_le_mul hxy hxy (mul_nonneg ht0 hqt0) (mul_nonneg hx0 hy0)
  have hnum : numerator q a b t ≤
      1 + (x + y) + 6 * (x * y) + (x + y) * (x * y) + (x * y) ^ 2 := by
    unfold numerator
    nlinarith
  have hd := den_pos (q := q) (t := t) (ht.trans_lt hx) (hqt.trans_lt hy)
  have hxyden := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  have hden : (1 - x) * (1 - y) ≤ (1 - t) * (1 - q * t) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  unfold Z
  exact (div_le_div_of_nonneg_right hnum hd.le).trans
    (div_le_div_of_nonneg_left (by positivity) hxyden hden)

include h in
theorem zeta_ge (i : ℕ) (hi : 2 ≤ i) : 1 ≤ Z q a b (q ^ i)⁻¹ := by
  obtain ⟨ht0, ht, hqt⟩ := h.inv_bounds i hi
  exact h.one_le_zeta_of_caps ht0.le ht (hqt.trans
    (by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 2) h.q_ge))

include h in
theorem zeta_le (i : ℕ) (hi : 2 ≤ i) : Z q a b (q ^ i)⁻¹ ≤ 8 := by
  obtain ⟨ht0, ht, hqt⟩ := h.inv_bounds i hi
  have hq2 : q⁻¹ ≤ (1 : ℚ) / 2 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 2) h.q_ge
  exact (h.zeta_le_of_caps ht0.le ht (hqt.trans hq2) (by norm_num) (by norm_num)).trans
    (by norm_num)

include h in
theorem zeta_le_large (hq : 64 ≤ q) (i : ℕ) (hi : 2 ≤ i) : Z q a b (q ^ i)⁻¹ ≤ 2 := by
  obtain ⟨ht0, _, hqt⟩ := h.inv_bounds i hi
  have hq64 : q⁻¹ ≤ (1 : ℚ) / 64 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 64) hq
  have ht : (q ^ i)⁻¹ ≤ (1 : ℚ) / 64 := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ q by linarith [h.q_ge]) ht0.le
    simpa only [one_mul] using hh.trans (hqt.trans hq64)
  exact (h.zeta_le_of_caps ht0.le ht (hqt.trans hq64) (by norm_num) (by norm_num)).trans
    (by norm_num)

private theorem w_one : w q a b 1 = numerator q a b 1 / (q * (q - 1)) := by
  have hI : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  rw [w, hI, Finset.prod_empty, mul_one]

private theorem w_step (j : ℕ) (hj : 1 ≤ j) :
    w q a b (j + 1) = w q a b j * Z q a b (q ^ (j + 1))⁻¹ := by
  rw [w, w, Finset.prod_Icc_succ_top (by omega)]
  ring

include h in
theorem w_pos (j : ℕ) : 0 < w q a b j := by
  unfold w
  have hd : 0 < q * (q - 1) := mul_pos h.q_pos (by linarith [h.q_ge])
  refine mul_pos (div_pos h.jac_pos hd) (Finset.prod_pos ?_)
  intro i hi
  exact zero_lt_one.trans_le (h.zeta_ge i (Finset.mem_Icc.mp hi).1)

include h in
theorem w_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    w q a b i ≤ w q a b j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [w_step j (hi.trans hij)]
    have hh := mul_le_mul_of_nonneg_left (h.zeta_ge (j + 1) (by omega)) (h.w_pos j).le
    exact ih.trans (by simpa only [mul_one] using hh)

include h in
private theorem w_one_le : w q a b 1 ≤ 21 / 2 := by
  rw [w_one, div_le_iff₀ (mul_pos h.q_pos (by linarith [h.q_ge]))]
  have hn0 : (0 : ℚ) ≤ h.N₁ := by positivity
  have hq := h.q_pos
  have hs := mul_le_mul h.n1_le h.n1_le hn0 (show 0 ≤ 2 * (q + 1) by positivity)
  have hid : numerator q a b 1 = (((h.N₁ : ℚ) ^ 2 + h.N₂) / 2) - q := by
    rw [h.n1_eq, h.n2_eq]
    unfold numerator
    ring
  nlinarith [h.n2_le, mul_nonneg (show 0 ≤ q - 2 by linarith [h.q_ge])
    (show 0 ≤ q by positivity)]

include h in
private theorem w_one_large (hq : 64 ≤ q) : w q a b 1 ≤ 2 := by
  rw [w_one, div_le_iff₀ (mul_pos h.q_pos (by linarith [h.q_ge]))]
  have hh := h.weil.2.1
  have hsq : a ^ 2 ≤ (q / 2) ^ 2 := by
    nlinarith [mul_nonneg h.q_pos.le (show 0 ≤ q - 64 by linarith)]
  have ha : a ≤ q / 2 := by
    by_contra! hh'
    nlinarith [mul_pos (sub_pos.mpr hh') (show 0 < a + q / 2 by linarith)]
  unfold numerator
  nlinarith [h.b_le, mul_le_mul_of_nonneg_right ha (show 0 ≤ q + 1 by
    linarith [h.q_pos]), mul_nonneg h.q_pos.le (show 0 ≤ q - 64 by linarith)]

include h in
theorem w_le (j : ℕ) (hj : 1 ≤ j) : w q a b j ≤ (21 / 2) * 8 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using h.w_one_le
  | succ j hj ih =>
    rw [w_step j hj]
    calc
      _ ≤ ((21 / 2) * 8 ^ (j - 1)) * 8 := mul_le_mul ih
        (h.zeta_le (j + 1) (by omega)) ((zero_le_one : (0 : ℚ) ≤ 1).trans
          (h.zeta_ge (j + 1) (by omega))) (by positivity)
      _ = _ := by rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring

include h in
theorem w_le_large (hq : 64 ≤ q) (j : ℕ) (hj : 1 ≤ j) : w q a b j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => simpa using h.w_one_large hq
  | succ j hj ih =>
    rw [w_step j hj, pow_succ (2 : ℚ) j]
    exact mul_le_mul ih (h.zeta_le_large hq (j + 1) (by omega))
      ((zero_le_one : (0 : ℚ) ≤ 1).trans (h.zeta_ge (j + 1) (by omega))) (by positivity)

end Inputs

/-- The sum of the ranks in the full interval, namely (j(j+1)/2). -/
def tri (j : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 j, i

theorem twice_tri (j : ℕ) : 2 * tri j = j * (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold tri at *
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc
      _ = 2 * (∑ i ∈ Finset.Icc 1 j, i) + 2 * (j + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem tri_eq (j : ℕ) : tri j = j * (j + 1) / 2 := by
  have h := twice_tri j
  omega

private theorem tri_add (i j : ℕ) : tri (i + j) = tri i + tri j + i * j := by
  have hj : (i + j) * (i + j + 1) = i * (i + 1) + j * (j + 1) + 2 * (i * j) := by
    ring
  rw [← twice_tri, ← twice_tri, ← twice_tri] at hj
  omega

private theorem tri_tail (j : ℕ) (hj : 1 ≤ j) :
    tri j = 1 + ∑ i ∈ Finset.Icc 2 j, i := by
  have hI : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [tri, hI, Finset.sum_insert (by simp)]

private theorem completed_factor (i : ℕ) :
    completedArtin q a b (q ^ i)⁻¹ = q ^ i * Z q a b (q ^ i)⁻¹ := by
  simp only [completedArtin, Z, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

namespace Inputs

variable {q a b : ℚ} (h : Inputs q a b)

include h in
theorem v_eq (j : ℕ) (hj : 1 ≤ j) : v q a b j = q ^ tri j * w q a b j := by
  have hj₀ : j ≠ 0 := by omega
  rw [v, ite_eq_right hj₀, w, tri_tail j hj, pow_add, pow_one]
  simp only [completed_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hq' : q - 1 ≠ 0 := by linarith [h.q_ge]
  field_simp [h.q_pos.ne', hq']

include h in
theorem v_eq_closed (j : ℕ) (hj : 1 ≤ j) :
    v q a b j = q ^ (j * (j + 1) / 2) * w q a b j := by
  rw [h.v_eq j hj, tri_eq]

include h in
theorem v_pos (j : ℕ) : 0 < v q a b j := by
  by_cases hj : j = 0
  · subst j
    norm_num [v]
  · rw [h.v_eq j (by omega)]
    exact mul_pos (pow_pos h.q_pos _) (h.w_pos j)

include h in
theorem kernel_nonneg (i j : ℕ) : 0 ≤ kernel edgeFactor (v q a b) i j := by
  unfold kernel edgeFactor
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (h.v_pos i).le) (h.v_pos j).le)
    (h.v_pos (i + j)).le

include h in
private theorem kernel_eq (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    kernel edgeFactor (v q a b) i j =
      edgeFactor * (w q a b i * w q a b j / w q a b (i + j)) / q ^ (i * j) := by
  rw [kernel, h.v_eq i hi, h.v_eq j hj, h.v_eq (i + j) (by omega)]
  rw [tri_add, pow_add q (tri i + tri j) _, pow_add q (tri i) (tri j)]
  field_simp [h.q_pos.ne', (h.w_pos (i + j)).ne']

include h in
private theorem w_ratio_le (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    w q a b i * w q a b j / w q a b (i + j) ≤ w q a b (min i j) := by
  rw [div_le_iff₀ (h.w_pos (i + j))]
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij]
    exact mul_le_mul_of_nonneg_left (h.w_mono hj (by omega)) (h.w_pos i).le
  · rw [min_eq_right hji, mul_comm (w q a b i)]
    exact mul_le_mul_of_nonneg_left (h.w_mono hi (by omega)) (h.w_pos j).le

include h in
private theorem kernel_le_of_w (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) {B : ℚ}
    (hB : w q a b (min i j) ≤ B) :
    kernel edgeFactor (v q a b) i j ≤ edgeFactor * B / q ^ (i * j) := by
  rw [h.kernel_eq i j hi hj]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((h.w_ratio_le i j hi hj).trans hB) (by norm_num [edgeFactor]))
    (pow_nonneg h.q_pos.le _)

include h in
theorem kernel_le_dyadic (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    kernel edgeFactor (v q a b) i j ≤ (2 / q) * MasterRecurrence.weight i j := by
  have hd : 1 ≤ min i j := le_min hi hj
  have hstep := h.kernel_le_of_w i j hi hj (h.w_le (min i j) hd)
  have hpow0 : 1 ≤ i * j := by
    simpa using Nat.mul_le_mul hi hj
  have hpow : q * (2 : ℚ) ^ (i * j - 1) ≤ q ^ (i * j) := by
    conv_rhs => rw [show i * j = 1 + (i * j - 1) by omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.q_ge _) h.q_pos.le
  have hp : 0 < q * (2 : ℚ) ^ (i * j - 1) := mul_pos h.q_pos (by positivity)
  calc
    _ ≤ (14 * 8 ^ (min i j - 1)) / q ^ (i * j) := by
      convert hstep using 1
      unfold edgeFactor
      ring
    _ ≤ (14 * 8 ^ (min i j - 1)) / (q * (2 : ℚ) ^ (i * j - 1)) :=
      div_le_div_of_nonneg_left (by positivity) hp hpow
    _ = _ := by
      unfold MasterRecurrence.weight
      conv_rhs => rw [show i * j = 1 + (i * j - 1) by omega, pow_add, pow_one]
      field_simp [h.q_pos.ne']

include h in
theorem kernel_le_large (hq : 64 ≤ q) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    kernel edgeFactor (v q a b) i j ≤ (8 / 3) / q ^ (i + j - 1) := by
  have hd : 1 ≤ min i j := le_min hi hj
  have hstep := h.kernel_le_of_w i j hi hj (h.w_le_large hq (min i j) hd)
  have he : (2 : ℚ) ^ (min i j - 1) ≤ q ^ ((min i j - 1) * (max i j - 1)) := by
    by_cases hD : 2 ≤ max i j
    · exact (pow_le_pow_left₀ (by norm_num) h.q_ge _).trans
        (pow_le_pow_right₀ (by linarith [h.q_ge]) (by
          simpa using Nat.mul_le_mul_left (min i j - 1) (show 1 ≤ max i j - 1 by omega)))
    · have hmin : min i j - 1 = 0 := by
        have hh : min i j ≤ max i j := (min_le_left _ _).trans (le_max_left _ _)
        omega
      simp [hmin]
  have hnum : edgeFactor * (2 : ℚ) ^ min i j ≤ (8 / 3) *
      q ^ ((min i j - 1) * (max i j - 1)) := by
    conv_lhs => rw [show min i j = 1 + (min i j - 1) by omega, pow_add, pow_one]
    unfold edgeFactor
    nlinarith
  apply hstep.trans
  rw [MasterRecurrence.split_exponents i j hi hj, pow_add]
  have h1 := pow_pos h.q_pos (i + j - 1)
  have h2 := pow_pos h.q_pos ((min i j - 1) * (max i j - 1))
  apply (div_le_iff₀ (mul_pos h1 h2)).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ h1.ne']
  exact hnum

end Inputs
end WengGenusTwo.OrdinaryWeights
