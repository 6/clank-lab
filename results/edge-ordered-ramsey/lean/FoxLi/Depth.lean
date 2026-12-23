import FoxLi.Rand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Capacities of the depths of the split tree. -/

namespace FoxLi
open Finset

/-- Capacity at depth `k`. -/
noncomputable def acap (D k : ℕ) : ℕ := ⌈(D:ℝ) * (3/4) ^ k⌉₊

structure Dep (D h b : ℕ) : Prop where
  one : ∀ k, 1 ≤ acap D k
  low : ∀ k, (D:ℝ) * (3/4) ^ k ≤ acap D k
  high : ∀ k < h, (acap D k : ℝ) ≤ 2 * (D * (3/4) ^ k)
  high' : ∀ k, (acap D k : ℝ) ≤ D * (3/4) ^ k + 1
  deep : ∀ k, h ≤ k → acap D k ≤ 1
  top : ∀ k, acap D k ≤ D
  anti : ∀ k k', k ≤ k' → acap D k' ≤ acap D k
  h64 : 64 ≤ h
  bh : b < h
  shallow : ∀ k < b, 1 ≤ (h:ℝ) ^ 2 * (3/4) ^ k
  bdeep : ∀ k, b ≤ k → (h:ℝ) ^ 2 * (3/4) ^ k ≤ 1
  hD : (4/3 : ℝ) ^ (h - 1) < D
  big : (4/3 : ℝ) * h ^ 4 ≤ D

lemma four_pow {h : ℕ} (hh : 64 ≤ h) : (4/3 : ℝ) * h ^ 4 ≤ (4/3) ^ (h - 1) := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have e : h + 1 - 1 = (h - 1) + 1 := by omega
    rw [e, pow_succ (4/3 : ℝ) (h - 1)]
    have h0 : (64:ℝ) ≤ h := by exact_mod_cast hh
    have : ((h:ℝ) + 1) ^ 4 ≤ 4/3 * h ^ 4 := by
      have h1 : (h:ℝ) + 1 ≤ 65/64 * h := by linarith
      calc ((h:ℝ) + 1) ^ 4 ≤ (65/64 * h) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
        _ = (65/64) ^ 4 * h ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    push_cast
    nlinarith

theorem exists_dep {D : ℕ} (hD : 10 ^ 8 ≤ D) : ∃ h b, Dep D h b := by
  have D0 : (10:ℝ) ^ 8 ≤ D := by exact_mod_cast hD
  have Dp : (0:ℝ) < D := by linarith [show (0:ℝ) < 10 ^ 8 by norm_num]
  have inv : ∀ k : ℕ, (3/4 : ℝ) ^ k * (4/3) ^ k = 1 := fun k => by
    rw [← mul_pow]; norm_num
  have ex : ∃ k : ℕ, (D:ℝ) * (3/4) ^ k ≤ 1 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (D:ℝ) (show (1:ℝ) < 4/3 by norm_num)
    refine ⟨k, ?_⟩
    have := inv k
    have p : (0:ℝ) < (3/4) ^ k := by positivity
    nlinarith
  classical
  set h := Nat.find ex with hh
  have hs : (D:ℝ) * (3/4) ^ h ≤ 1 := Nat.find_spec ex
  have hm : ∀ k < h, 1 < (D:ℝ) * (3/4) ^ k := fun k hk => not_le.mp (Nat.find_min ex hk)
  have h64 : 64 ≤ h := by
    by_contra hn
    push Not at hn
    have : (3/4 : ℝ) ^ 63 ≤ (3/4) ^ h := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (10:ℝ) ^ 8 * (3/4) ^ 63 ≤ D * (3/4) ^ h :=
      mul_le_mul D0 this (by positivity) Dp.le
    have h3 : (1:ℝ) < 10 ^ 8 * (3/4) ^ 63 := by norm_num
    linarith
  have hDl : (4/3 : ℝ) ^ (h - 1) < D := by
    have h1 := hm (h - 1) (by omega)
    have h2 := inv (h - 1)
    have p : (0:ℝ) < (4/3) ^ (h - 1) := by positivity
    have := mul_lt_mul_of_pos_right h1 p
    rw [one_mul, mul_assoc, h2, mul_one] at this
    exact this
  have fp := four_pow h64
  have h0 : (64:ℝ) ≤ h := by exact_mod_cast h64
  have ex2 : ∃ k : ℕ, (h:ℝ) ^ 2 * (3/4) ^ k ≤ 1 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((h:ℝ) ^ 2) (show (1:ℝ) < 4/3 by norm_num)
    refine ⟨k, ?_⟩
    have := inv k
    have p : (0:ℝ) < (3/4) ^ k := by positivity
    nlinarith
  have up : ∀ k, (acap D k : ℝ) ≤ D * (3/4) ^ k + 1 := fun k =>
    (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨h, Nat.find ex2, ⟨fun k => Nat.one_le_ceil_iff.mpr (by positivity), fun k => Nat.le_ceil _,
    fun k hk => by linarith [up k, hm k hk], up, fun k hk => ?_, fun k => ?_, fun k k' hk => ?_, h64, ?_,
    fun k hk => (not_le.mp (Nat.find_min ex2 hk)).le, fun k hk => ?_, hDl, by linarith⟩⟩
  · refine Nat.ceil_le.mpr ?_
    have : (3/4 : ℝ) ^ k ≤ (3/4) ^ h := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    push_cast; nlinarith
  · refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_right Dp.le (pow_le_one₀ (by norm_num) (by norm_num))
  · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) Dp.le)
  · have : Nat.find ex2 ≤ h - 1 := by
      refine Nat.find_min' ex2 ?_
      have h2 := inv (h - 1)
      have p : (0:ℝ) < (3/4) ^ (h - 1) := by positivity
      have : (h:ℝ) ^ 2 ≤ (4/3) ^ (h - 1) := by nlinarith [sq_nonneg (h:ℝ), sq_nonneg ((h:ℝ)^2 - 1)]
      nlinarith
    omega
  · have := Nat.find_spec ex2
    have h3 : (3/4 : ℝ) ^ k ≤ (3/4) ^ Nat.find ex2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans this

/-- `(k+1)² (3/4)^k` stays below nine. -/
lemma sq_pow_le (k : ℕ) : ((k:ℝ) + 1) ^ 2 * (3/4) ^ k ≤ 9 := by
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> norm_num
  · induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (7:ℝ) ≤ k := by exact_mod_cast hk
      have : ((k:ℝ) + 1 + 1) ^ 2 * (3/4) ≤ (k + 1) ^ 2 := by nlinarith
      push_cast
      calc _ = (((k:ℝ) + 1 + 1) ^ 2 * (3/4)) * (3/4) ^ k := by rw [pow_succ]; ring
        _ ≤ (k + 1) ^ 2 * (3/4) ^ k := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 9 := ih

/-- Room at the shallow depths: a small power of `n` beats every power of `h` that occurs. -/
lemma dep_log {D h b n : ℕ} (A : Dep D h b) (hn : D ^ 1000 ≤ n) (k : ℕ) (hk : k < b) :
    (5:ℝ) * Real.log h ≤ Real.log n * (150 / ((k:ℝ) + 1) ^ 2) := by
  have h64 : (64:ℝ) ≤ h := by exact_mod_cast A.h64
  have h0 : (0:ℝ) < h := by linarith
  have L0 : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have l43 : (1:ℝ)/4 ≤ Real.log (4/3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
    norm_num at this ⊢; linarith
  -- lower bound for `log n`
  have ln : 146 * (h:ℝ) ≤ Real.log n := by
    have D1 : (0:ℝ) < D := lt_trans (by positivity) A.hD
    have h1 : 1000 * Real.log D ≤ Real.log n := by
      have : ((D:ℝ) ^ 1000) ≤ n := by exact_mod_cast hn
      have := Real.log_le_log (by positivity) this
      rwa [Real.log_pow] at this
    have h2 : ((h - 1 : ℕ) : ℝ) * Real.log (4/3) ≤ Real.log D := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) A.hD.le
    have h3 : ((h - 1 : ℕ) : ℝ) = h - 1 := by
      rw [Nat.cast_sub (by have := A.h64; omega)]; simp
    rw [h3] at h2
    nlinarith
  -- upper bound for `k`
  have k1 : (k:ℝ) ≤ 8 * Real.log h := by
    have h1 := A.shallow k hk
    have h2 : (4/3 : ℝ) ^ k ≤ h ^ 2 := by
      have e : (3/4 : ℝ) ^ k * (4/3) ^ k = 1 := by rw [← mul_pow]; norm_num
      have p : (0:ℝ) < (4/3) ^ k := by positivity
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_left l43 (Nat.cast_nonneg (α := ℝ) k)]
  set u := (h:ℝ) ^ (1/4 : ℝ)
  have u1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have Lu : Real.log h ≤ 4 * u := by
    have := Real.log_le_rpow_div h0.le (show (0:ℝ) < 1/4 by norm_num)
    linarith
  have u4 : u ^ 4 = h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have k2 : (k:ℝ) + 1 ≤ 33 * u := by linarith
  have pos : (0:ℝ) < ((k:ℝ) + 1) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ pos]
  have k3 : ((k:ℝ) + 1) ^ 2 ≤ (33 * u) ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
  have u3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ u1 (by norm_num)
  calc 5 * Real.log h * ((k:ℝ) + 1) ^ 2 ≤ 5 * (4 * u) * (33 * u) ^ 2 :=
        mul_le_mul (by linarith) k3 pos.le (by positivity)
    _ = 21780 * u ^ 3 := by ring
    _ ≤ 21780 * h := by rw [← u4]; linarith
    _ ≤ Real.log n * 150 := by linarith

end FoxLi
