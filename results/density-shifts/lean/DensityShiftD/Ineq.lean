import Mathlib

/-!
# Two inequalities for small and middle cubes
-/

namespace DensityShiftD

/-- `(1-x)^n ≥ 1 - n x`. -/
lemma bern (n : ℕ) {x : ℝ} (hx : x ≤ 1) : 1 - n * x ≤ (1 - x) ^ n := by
  have := one_add_mul_le_pow (a := -x) (by linarith) n
  calc 1 - n * x = 1 + n * -x := by ring
    _ ≤ (1 + -x) ^ n := this
    _ = _ := by ring

/-- Cubes with `m ≤ n ≤ c₁ M`. -/
lemma small_ineq {d m n : ℕ} {a M E c1 : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hM : 0 < M)
    (hE : E = (m : ℝ) ^ d + 1) (hp : 0 < (d : ℝ) - a) (hc0 : 0 < c1)
    (hc1 : 4 * 12 ^ d * c1 ^ ((d : ℝ) - a) ≤ 1) (hME : M ^ ((d : ℝ) - a) ≤ 2 * E)
    (hn : (n : ℝ) ≤ c1 * M) :
    (((n / m + 1) ^ d + 2 ^ d * ((n + 1) / m + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ a := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have b0 : (1 : ℝ) ≤ n / m := by rw [le_div_iff₀ hm0]; linarith
  have b1 : ((n / m : ℕ) : ℝ) + 1 ≤ 3 * n / m := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := m)
    have e : 3 * (n : ℝ) / m = 3 * (n / m) := by ring
    rw [e]; linarith
  have b2 : (((n + 1) / m : ℕ) : ℝ) + 1 ≤ 3 * n / m := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := n + 1) (n := m)
    have h2 : ((n + 1 : ℕ) : ℝ) / m ≤ 2 * (n / m) := by
      rw [← mul_div_assoc]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hm0.le
    have e : 3 * (n : ℝ) / m = 3 * (n / m) := by ring
    rw [e]; linarith
  have hmd : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hm)
  have h4 : (n : ℝ) ^ ((d : ℝ) - a) ≤ c1 ^ ((d : ℝ) - a) * (4 * (m : ℝ) ^ d) := by
    calc (n : ℝ) ^ ((d : ℝ) - a) ≤ (c1 * M) ^ ((d : ℝ) - a) :=
          Real.rpow_le_rpow hn0.le hn hp.le
      _ = c1 ^ ((d : ℝ) - a) * M ^ ((d : ℝ) - a) := Real.mul_rpow hc0.le hM.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (n : ℝ) ^ d = (n : ℝ) ^ a * (n : ℝ) ^ ((d : ℝ) - a) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; congr 1; ring
  have h6 : (12 * (n : ℝ) / m) ^ d ≤ (n : ℝ) ^ a := by
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity), h5]
    have h7 : (12 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) - a) ≤ (m : ℝ) ^ d := by
      calc _ ≤ (12 : ℝ) ^ d * (c1 ^ ((d : ℝ) - a) * (4 * (m : ℝ) ^ d)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (4 * 12 ^ d * c1 ^ ((d : ℝ) - a)) * (m : ℝ) ^ d := by ring
        _ ≤ 1 * (m : ℝ) ^ d := mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = _ := one_mul _
    calc _ = (n : ℝ) ^ a * ((12 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) - a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  refine le_trans ?_ h6
  push_cast
  have c1' : (((n / m : ℕ) : ℝ) + 1) ^ d ≤ (3 * n / m) ^ d := pow_le_pow_left₀ (by positivity) b1 d
  have c2 : ((((n + 1) / m : ℕ) : ℝ) + 1) ^ d ≤ (3 * n / m) ^ d :=
    pow_le_pow_left₀ (by positivity) b2 d
  have c3 : (12 * (n : ℝ) / m) ^ d = 2 ^ d * 2 ^ d * (3 * n / m) ^ d := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have c4 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have c5 : (0 : ℝ) ≤ (3 * n / m) ^ d := by positivity
  have c6 : (1 : ℝ) + 2 ^ d ≤ 2 ^ d * 2 ^ d := by nlinarith
  calc _ ≤ (3 * (n : ℝ) / m) ^ d + 2 ^ d * (3 * n / m) ^ d := by gcongr
    _ = (1 + 2 ^ d) * (3 * n / m) ^ d := by ring
    _ ≤ _ := by rw [c3]; exact mul_le_mul_of_nonneg_right c6 c5

/-- Cubes with `c₁ M ≤ n ≤ (1-τ) M`. -/
lemma mid_ineq {d n w ρ En : ℕ} {a M c1 τ θ ε : ℝ} (hd : 3 ≤ d) (hM : 0 < M) (ha : 0 < a)
    (hp : 0 < (d : ℝ) - a) (hp1 : (d : ℝ) - a ≤ 1) (hc0 : 0 < c1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hEn : 0 < En) (hME : M ^ ((d : ℝ) - a) ≤ En * (1 + 4 * θ)) (hθ0 : 0 < θ)
    (hθ : 8 * θ ≤ ((d : ℝ) - a) * τ)
    (hn1 : c1 * M ≤ n) (hn2 : (n : ℝ) ≤ (1 - τ) * M)
    (hS : 4 ^ d * ((w : ℝ) ^ (d - 1) * ρ) ≤ ε * M ^ a) (hD : M ^ (d - 1) ≤ ε * M ^ a)
    (hε : 4 * ε ≤ ((d : ℝ) - a) * τ * c1 ^ a) :
    ((n ^ (d - 1) * (n / En + 1) + 2 ^ d * ((2 * w) ^ (d - 1) * (2 * ρ)) : ℕ) : ℝ) ≤
      (n : ℝ) ^ a := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hE : (0 : ℝ) < En := by exact_mod_cast hEn
  have hnM : (n : ℝ) ≤ M := by nlinarith
  set p : ℝ := (d : ℝ) - a with hpdef
  have h5 : (n : ℝ) ^ (d - 1) * n = (n : ℝ) ^ a * (n : ℝ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← Real.rpow_add hn0, ← Real.rpow_natCast]
    congr 1; rw [hpdef]; ring
  have h6 : (n : ℝ) ^ p ≤ (1 - p * τ / 2) * En := by
    have k1 : (1 - τ) ^ p ≤ 1 - p * τ := by
      have := rpow_one_add_le_one_add_mul_self (s := -τ) (p := p) (by linarith) hp.le hp1
      calc (1 - τ) ^ p = (1 + -τ) ^ p := by ring_nf
        _ ≤ 1 + p * -τ := this
        _ = _ := by ring
    have k2 : 0 ≤ 1 - p * τ := by nlinarith
    calc (n : ℝ) ^ p ≤ ((1 - τ) * M) ^ p := Real.rpow_le_rpow hn0.le hn2 hp.le
      _ = (1 - τ) ^ p * M ^ p := Real.mul_rpow (by linarith) hM.le
      _ ≤ (1 - p * τ) * (En * (1 + 4 * θ)) := by gcongr
      _ = ((1 - p * τ) * (1 + 4 * θ)) * En := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hE.le
        have : 0 ≤ p * τ * θ := by positivity
        nlinarith
  have h7 : (n : ℝ) ^ (d - 1) * ((n / En : ℕ) : ℝ) ≤ (n : ℝ) ^ a * (1 - p * τ / 2) := by
    calc _ ≤ (n : ℝ) ^ (d - 1) * (n / En) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      _ = (n : ℝ) ^ (d - 1) * n / En := by ring
      _ = (n : ℝ) ^ a * (n : ℝ) ^ p / En := by rw [h5]
      _ ≤ _ := by
        rw [div_le_iff₀ hE, mul_assoc]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h8 : (n : ℝ) ^ (d - 1) ≤ ε * M ^ a := (pow_le_pow_left₀ hn0.le hnM _).trans hD
  have h9 : c1 ^ a * M ^ a ≤ (n : ℝ) ^ a := by
    rw [← Real.mul_rpow hc0.le hM.le]; exact Real.rpow_le_rpow (by positivity) hn1 ha.le
  have h10 : 2 * ε * M ^ a ≤ p * τ / 2 * (n : ℝ) ^ a := by
    calc 2 * ε * M ^ a ≤ (p * τ * c1 ^ a / 2) * M ^ a :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p * τ / 2 * (c1 ^ a * M ^ a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h11 : (2 : ℝ) ^ d * ((2 * w) ^ (d - 1) * (2 * ρ)) = 4 ^ d * ((w : ℝ) ^ (d - 1) * ρ) := by
    have e1 : (4 : ℝ) ^ d = 2 ^ d * (2 ^ (d - 1) * 2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← mul_pow]; norm_num
    rw [e1, mul_pow]; ring
  push_cast
  rw [h11]
  linarith

end DensityShiftD
