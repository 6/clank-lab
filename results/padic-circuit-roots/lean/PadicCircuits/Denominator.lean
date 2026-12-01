import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

namespace LocalFewnomial

open Polynomial

/-- Clearing the denominator of a rational equation by a high power retains
its Wronskian in the derivative, up to a multiple of the new exponent. -/
theorem derivative_clear_denominator {R : Type*} [CommRing R] (P Q : R[X]) (k : ℕ) :
    derivative ((P - Q) * Q ^ (k + 1)) =
      Q ^ k * (derivative P * Q - P * derivative Q +
        C (k + 2 : R) * (P - Q) * derivative Q) := by
  rw [derivative_mul, derivative_sub, derivative_pow_succ, pow_succ]
  simp only [map_add, map_one, map_ofNat]
  ring

/-- A positive prime power can be chosen as the clearing exponent while
making its p-adic norm times any given nonnegative error smaller than b. -/
theorem exists_small_clearing_power {p : ℕ} [hp : Fact p.Prime] (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ N : ℕ, 2 ≤ p ^ N ∧ ‖((p ^ N : ℕ) : ℚ_[p])‖ * a < b := by
  have hpos : 0 < a + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hb hpos) (Padic.norm_p_lt_one (p := p))
  refine ⟨n + 1, ?_, ?_⟩
  · calc
      2 ≤ p := hp.out.two_le
      _ ≤ p ^ (n + 1) := Nat.le_self_pow (by omega) p
  · rw [Nat.cast_pow, norm_pow]
    have hle : ‖(p : ℚ_[p])‖ ^ (n + 1) ≤ ‖(p : ℚ_[p])‖ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (le_of_lt Padic.norm_p_lt_one)
    calc
      ‖(p : ℚ_[p])‖ ^ (n + 1) * a ≤ ‖(p : ℚ_[p])‖ ^ n * (a + 1) :=
        mul_le_mul hle (by linarith) ha (pow_nonneg (norm_nonneg _) _)
      _ < b := (lt_div_iff₀ hpos).mp hn

/-- A perturbation strictly smaller than the maximal weighted coefficient
preserves every maximizing index at the specified real radius. -/
theorem weighted_maxima_of_small_error {p : ℕ} [Fact p.Prime]
    (W E : ℚ_[p][X]) {r M : ℝ} (hr : 0 < r)
    (hW : ∀ i, ‖W.coeff i‖ * r ^ i ≤ M)
    (hE : ∀ i, ‖E.coeff i‖ * r ^ i < M) (i : ℕ) :
    ‖(W + E).coeff i‖ * r ^ i ≤ M ∧
      (‖(W + E).coeff i‖ * r ^ i = M ↔ ‖W.coeff i‖ * r ^ i = M) := by
  rw [coeff_add]
  have hri : 0 < r ^ i := pow_pos hr _
  by_cases hi : ‖W.coeff i‖ * r ^ i = M
  · have hlt : ‖E.coeff i‖ < ‖W.coeff i‖ := by
      exact (mul_lt_mul_iff_left₀ hri).mp (hi ▸ hE i)
    rw [Padic.add_eq_max_of_ne (ne_of_gt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hW i, Iff.rfl⟩
  · have hWi := lt_of_le_of_ne (hW i) hi
    have hsum : ‖W.coeff i + E.coeff i‖ * r ^ i < M := by
      calc
        _ ≤ max ‖W.coeff i‖ ‖E.coeff i‖ * r ^ i :=
          mul_le_mul_of_nonneg_right (Padic.nonarchimedean _ _) hri.le
        _ = max (‖W.coeff i‖ * r ^ i) (‖E.coeff i‖ * r ^ i) :=
          by
          rcases le_total ‖W.coeff i‖ ‖E.coeff i‖ with h | h
          · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hri.le)]
          · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hri.le)]
        _ < M := max_lt hWi (hE i)
    exact ⟨hsum.le, iff_of_false hsum.ne hi⟩

end LocalFewnomial
