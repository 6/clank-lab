import Mathlib

/-! # Elementary inequalities for `Separation.lean`

`k = ρ₀/ρ₁`, `z = k^(2/5)`, `v² = T` is a density ratio, `y = (1 + k²)/(1 - k²)`. No flow appears here. -/

namespace DetachedShock

/-- **Reduction to `a = 2/5`.** If `T^a ≤ 1 + (1 - k^a) y` and `b ≤ a`, then `T^b ≤ 1 + (1 - k^b) y`. -/
theorem rpow_bound_of_le {T k y a b : ℝ} (hT : 0 < T) (hk : 0 < k) (hk1 : k < 1) (hy : 0 ≤ y)
    (hb : 0 < b) (hab : b ≤ a) (h : T ^ a ≤ 1 + (1 - k ^ a) * y) : T ^ b ≤ 1 + (1 - k ^ b) * y := by
  have hr : 1 ≤ a / b := (one_le_div hb).2 hab
  have hz0 : 0 < k ^ b := Real.rpow_pos_of_pos hk b
  have hz1 : k ^ b < 1 := Real.rpow_lt_one hk.le hk1 hb
  have hP : 0 ≤ (1 - k ^ b) * y := mul_nonneg (by linarith) hy
  have e : ∀ x : ℝ, 0 < x → x ^ a = (x ^ b) ^ (a / b) := fun x hx => by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hb.ne']
  have h1 : 1 + a / b * ((1 - k ^ b) * y) ≤ (1 + (1 - k ^ b) * y) ^ (a / b) :=
    one_add_mul_self_le_rpow_one_add (by linarith) hr
  have h2 : 1 + a / b * (k ^ b - 1) ≤ k ^ a := by
    have := one_add_mul_self_le_rpow_one_add (s := k ^ b - 1) (by linarith) hr
    rwa [add_sub_cancel, ← e k hk] at this
  have h3 : (T ^ b) ^ (a / b) ≤ (1 + (1 - k ^ b) * y) ^ (a / b) := by
    rw [← e T hT]
    have := mul_le_mul_of_nonneg_right h2 hy
    linarith
  exact (Real.rpow_le_rpow_iff (Real.rpow_pos_of_pos hT b).le (by linarith) (by linarith)).1 h3

/-- One interval `z₀ ≤ z ≤ z₁` of the inequality in `k` alone. -/
theorem core_step {z k v z₀ z₁ B K V : ℝ} (hk : 0 < k) (hkz : k ^ 2 = z ^ 5) (hv : 0 < v)
    (h : v ^ 4 * (1 - k ^ 2) ^ 5 ≤ (1 - k ^ 2 + (1 - z) * (1 + k ^ 2)) ^ 5)
    (h0 : 0 ≤ z₀) (hz0 : z₀ ≤ z) (hz1 : z ≤ z₁) (hB : z₁ ^ 2 ≤ B) (h1 : z₁ < 1)
    (c1 : 1 ≤ B * (1 + z₀ + z₀ ^ 2 + z₀ ^ 4) + (B - z₁ ^ 2) * z₀ ^ 3)
    (hK : 0 < K) (c2 : z₁ ^ 5 ≤ K ^ 2) (hV : 0 < V) (c3 : (1 + B) ^ 5 ≤ V ^ 4)
    (c4 : (V ^ 2 - 1) * (1 + K) < 2 * (1 - K) * V) :
    (v ^ 2 - 1) * (1 + k) < 2 * (1 - k) * v := by
  have hz : 0 ≤ z := h0.trans hz0
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hB
  have hz5 : z ^ 5 < 1 := pow_lt_one₀ hz (by linarith) (by norm_num)
  -- `(1 - z)(1 + z⁵) ≤ B (1 - z⁵)`
  have hx : 1 + z ^ 5 ≤ B * (1 + z + z ^ 2 + z ^ 3 + z ^ 4) := by
    have a1 : z ^ 5 ≤ z₁ ^ 2 * z ^ 3 := by
      have : z ^ 2 ≤ z₁ ^ 2 := by gcongr
      calc z ^ 5 = z ^ 2 * z ^ 3 := by ring
        _ ≤ _ := by gcongr
    have a2 : B * (1 + z₀ + z₀ ^ 2 + z₀ ^ 4) ≤ B * (1 + z + z ^ 2 + z ^ 4) := by gcongr
    have a3 : (B - z₁ ^ 2) * z₀ ^ 3 ≤ (B - z₁ ^ 2) * z ^ 3 :=
      mul_le_mul_of_nonneg_left (by gcongr) (by linarith)
    linarith
  have hx' : (1 - z) * (1 + k ^ 2) ≤ B * (1 - k ^ 2) := by
    rw [hkz]
    calc (1 - z) * (1 + z ^ 5) ≤ (1 - z) * (B * (1 + z + z ^ 2 + z ^ 3 + z ^ 4)) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
      _ = _ := by ring
  have hp : 0 < 1 - k ^ 2 := by rw [hkz]; linarith
  have hvV : v ≤ V := by
    refine le_of_not_gt fun hlt => ?_
    have b1 : v ^ 4 * (1 - k ^ 2) ^ 5 ≤ (1 + B) ^ 5 * (1 - k ^ 2) ^ 5 := by
      refine h.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ ?_ (by linarith) 5
      have := mul_nonneg (by linarith : 0 ≤ 1 - z) (by positivity : 0 ≤ 1 + k ^ 2)
      linarith
    have b2 := le_of_mul_le_mul_right b1 (pow_pos hp 5)
    have b3 : V ^ 4 < v ^ 4 := by gcongr
    linarith
  have hkK : k ≤ K := by
    refine le_of_not_gt fun hlt => ?_
    have b1 : K ^ 2 < k ^ 2 := by gcongr
    have b2 : z ^ 5 ≤ z₁ ^ 5 := by gcongr
    linarith
  -- both sides are monotone
  have hk1 : k < 1 := by nlinarith
  have hK1 : 0 < 1 - K ∨ K ≥ 1 := by rcases lt_or_ge K 1 with h | h <;> [left; right] <;> linarith
  rcases hK1 with hK1 | hK1
  · have d1 : (v ^ 2 - 1) * V ≤ (V ^ 2 - 1) * v := by nlinarith [mul_pos hv hV]
    have d2 : (V ^ 2 - 1) * v * (1 + K) < 2 * (1 - K) * V * v := by nlinarith
    have d3 : (v ^ 2 - 1) * V * (1 + K) < 2 * (1 - K) * V * v :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right d1 (by linarith)) d2
    have d4 : (v ^ 2 - 1) * (1 + K) < 2 * (1 - K) * v := by
      refine lt_of_mul_lt_mul_right (a := V) ?_ hV.le
      linarith
    rcases le_or_gt (v ^ 2 - 1) 0 with e | e
    · have : (v ^ 2 - 1) * (1 + k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg e (by linarith)
      have : 0 < 2 * (1 - k) * v := by have : 0 < 1 - k := by linarith
                                       positivity
      linarith
    · have f1 : (v ^ 2 - 1) * (1 + k) ≤ (v ^ 2 - 1) * (1 + K) := by gcongr
      have f2 : 2 * (1 - K) * v ≤ 2 * (1 - k) * v := by gcongr
      linarith
  · exfalso
    have hV1 : 1 ≤ V ^ 4 := le_trans (one_le_pow₀ (by linarith)) c3
    have hV2 : 1 ≤ V := by
      by_contra hc
      exact absurd (pow_lt_one₀ hV.le (not_le.1 hc) (by norm_num : (4 : ℕ) ≠ 0)) (not_lt.2 hV1)
    have : 0 ≤ (V ^ 2 - 1) * (1 + K) := mul_nonneg (by nlinarith) (by linarith)
    have : 2 * (1 - K) * V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hV.le
    linarith

/-- **The inequality in `k` alone**, `z = k^(2/5) ≤ 63/100`, `v² = T`: no shock from `P₀` turns by `(1 - k)/(1 + k)`. -/
theorem core {z k v : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (hkz : k ^ 2 = z ^ 5) (hv : 0 < v) (hz1 : z ≤ 63 / 100)
    (h : v ^ 4 * (1 - k ^ 2) ^ 5 ≤ (1 - k ^ 2 + (1 - z) * (1 + k ^ 2)) ^ 5) :
    (v ^ 2 - 1) * (1 + k) < 2 * (1 - k) * v := by
  rcases le_total z (3 / 20) with h1 | h1
  · exact core_step (B := 1) (K := 9 / 1000) (V := 2379 / 1000) hk hkz hv h le_rfl hz h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (9 / 25) with h2 | h2
  · exact core_step (B := 851 / 1000) (K := 39 / 500) (V := 54 / 25) hk hkz hv h (by norm_num) h1 h2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (13 / 25) with h3 | h3
  · exact core_step (B := 653 / 1000) (K := 39 / 200) (V := 15 / 8) hk hkz hv h (by norm_num) h2 h3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total z (3 / 5) with h4 | h4
  · exact core_step (B := 21 / 40) (K := 279 / 1000) (V := 339 / 200) hk hkz hv h (by norm_num) h3 h4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact core_step (B := 471 / 1000) (K := 79 / 250) (V := 1621 / 1000) hk hkz hv h (by norm_num) h4 hz1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DetachedShock
