import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The coefficient index bound from the enlarged-disk derivative estimate. -/

namespace LocalFewnomial

/-- A nonzero coefficient maximal at radius one has index at most twice a
maximal derivative index at radius `√p`, plus sixteen. -/
theorem polynomial_index_le_of_derivative
    {p : ℕ} [hp : Fact p.Prime] (H : Polynomial ℚ_[p]) (K J : ℕ) (ρ : ℝ)
    (_hnonconstant : 0 < H.natDegree) (hρ : 1 < ρ) (hρsq : ρ ^ 2 = (p : ℝ)) (hK : 1 ≤ K)
    (hcoeff : H.coeff K ≠ 0)
    (hmax : ∀ i, ‖H.coeff i‖ ≤ ‖H.coeff K‖)
    (hderiv : ∀ i, ‖H.derivative.coeff i‖ * ρ ^ i ≤
      ‖H.derivative.coeff J‖ * ρ ^ J) :
    K ≤ 16 + 2 * J := by
  by_contra hle
  have hlarge := Nat.lt_of_not_ge hle
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hsucc : K - 1 + 1 = K := by omega
  have hcastK : ((K - 1 : ℕ) : ℚ_[p]) + 1 = (K : ℚ_[p]) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℚ_[p])) hsucc
  have hcompare := hderiv (K - 1)
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hsucc, hcastK,
    norm_mul, norm_mul] at hcompare
  have hjnorm : ‖(J : ℚ_[p]) + 1‖ ≤ 1 := by
    exact_mod_cast Padic.norm_int_le_one (p := p) ((J : ℤ) + 1)
  have hjcoeff :
      ‖H.coeff (J + 1)‖ * ‖(J : ℚ_[p]) + 1‖ ≤ ‖H.coeff K‖ :=
    calc
      _ ≤ ‖H.coeff (J + 1)‖ * 1 := mul_le_mul_of_nonneg_left hjnorm (norm_nonneg _)
      _ ≤ _ := by simpa using hmax (J + 1)
  have hnorm : ‖(K : ℚ_[p])‖ * ρ ^ (K - 1) ≤ ρ ^ J := by
    apply le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hcoeff)
    calc
      ‖H.coeff K‖ * (‖(K : ℚ_[p])‖ * ρ ^ (K - 1)) =
          (‖H.coeff K‖ * ‖(K : ℚ_[p])‖) * ρ ^ (K - 1) := by rw [mul_assoc]
      _ ≤ (‖H.coeff (J + 1)‖ * ‖(J : ℚ_[p]) + 1‖) * ρ ^ J := hcompare
      _ ≤ ‖H.coeff K‖ * ρ ^ J := mul_le_mul_of_nonneg_right hjcoeff (pow_nonneg hρpos.le _)
  have hsplit : K - 1 = K - 1 - J + J := by omega
  have hscaled : ‖(K : ℚ_[p])‖ * ρ ^ (K - 1 - J) ≤ 1 := by
    apply le_of_mul_le_mul_right ?_ (pow_pos hρpos J)
    rw [one_mul, mul_assoc, ← pow_add, ← hsplit]
    exact hnorm
  let r := (K - 1 - J) / 2
  have hr : 5 ≤ r := by dsimp [r]; omega
  have hKr : K ≤ 4 * r := by dsimp [r]; omega
  have hpow2 (v : ℕ) : 4 * (v + 5) < 2 ^ (v + 5) := by
    induction v with
    | zero => decide
    | succ v ih =>
      change 4 * (v + 5 + 1) < 2 ^ (v + 5 + 1)
      rw [pow_succ]
      omega
  have hKpow : K < p ^ r :=
    calc
      K ≤ 4 * r := hKr
      _ < 2 ^ r := by
        have heq : r - 5 + 5 = r := by omega
        simpa only [heq] using hpow2 (r - 5)
      _ ≤ p ^ r := Nat.pow_le_pow_left hp.out.two_le _
  have hpowρ : (p : ℝ) ^ r ≤ ρ ^ (K - 1 - J) :=
    calc
      (p : ℝ) ^ r = ρ ^ (2 * r) := by rw [pow_mul, hρsq]
      _ ≤ ρ ^ (K - 1 - J) := pow_le_pow_right₀ hρ.le (by dsimp [r]; omega)
  have hmul : ‖(K : ℚ_[p])‖ * (p : ℝ) ^ r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpowρ (norm_nonneg _)).trans hscaled
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hnormp : ‖(K : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ r := by
    calc
      ‖(K : ℚ_[p])‖ ≤ 1 / (p : ℝ) ^ r := (le_div_iff₀ (pow_pos hpPos r)).mpr hmul
      _ = ‖(p : ℚ_[p])‖ ^ r := by simp [one_div, inv_pow]
  have hq : padicNorm p (K : ℚ) ≤ (p : ℚ) ^ (-(r : ℤ)) := by
    have hcast : ‖(K : ℚ_[p])‖ = (padicNorm p (K : ℚ) : ℝ) := by
      rw [← Padic.eq_padicNorm]
      norm_cast
    have hcastp : ‖(p : ℚ_[p])‖ ^ r = (((p : ℚ) ^ (-(r : ℤ)) : ℚ) : ℝ) := by
      simp [zpow_neg, inv_pow]
    rw [hcast, hcastp] at hnormp
    exact_mod_cast hnormp
  have hdiv := (padicNorm.dvd_iff_norm_le (p := p) (n := r) (z := (K : ℤ))).mpr hq
  have hdivNat : p ^ r ∣ K := by exact_mod_cast hdiv
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < K) hKpow) hdivNat

end LocalFewnomial
