import PadicCircuits.Statement
import PadicCircuits.PrincipalUnits
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Injectivity of the monomial map on phase-one points above an odd prime. -/

namespace LocalFewnomial

open scoped BigOperators

variable {p m n r : ℕ} [Fact p.Prime]

/-- Composing Laurent monomial maps multiplies their exponent matrices. -/
theorem monomial_matrix_mul (A : Matrix (Fin r) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℚ_[p]) (hx : ∀ j, x j ≠ 0)
    (i : Fin r) :
    monomial (A i) (fun k ↦ monomial (B k) x) = monomial ((A * B) i) x := by
  unfold monomial
  calc
    (∏ k, (∏ j, x j ^ B k j) ^ A i k) = ∏ k, ∏ j, (x j ^ B k j) ^ A i k := by
      exact Finset.prod_congr rfl fun k _ ↦ (Finset.prod_zpow ..).symm
    _ = ∏ j, ∏ k, (x j ^ B k j) ^ A i k := Finset.prod_comm
    _ = ∏ j, x j ^ (A * B) i j := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [Matrix.mul_apply, ← zpow_mul']
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, zpow_add₀ (hx j), ih]

/-- The quotient of two nonzero p-adics of phase one has phase one. -/
theorem PhaseOne.div {x y : ℚ_[p]} (hx : PhaseOne x) (hy : PhaseOne y) :
    PhaseOne (x / y) := by
  obtain ⟨hx, e, t, ht, rfl⟩ := hx
  obtain ⟨hy, f, s, hs, rfl⟩ := hy
  let v : ℚ_[p] := 1 + p * s
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hps : ‖(p : ℚ_[p]) * s‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt Padic.norm_p_lt_one
  have hvnorm : ‖v‖ = 1 := by
    have hne : ‖(1 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) * s‖ := by
      rw [norm_one]
      exact hps.ne'
    rw [show v = 1 + p * s from rfl, Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hps.le]
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hvnorm
  refine ⟨div_ne_zero hx hy, e - f, (t - s) / v, ?_, ?_⟩
  · rw [norm_div, hvnorm, div_one, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le ht (by simpa using hs))
  · rw [← div_mul_div_comm, ← zpow_sub₀ hp]
    congr 1
    change (1 + (p : ℚ_[p]) * t) / v = 1 + p * ((t - s) / v)
    field_simp [hv]
    dsimp [v]
    ring

private theorem monomial_div (a : Fin n → ℤ) (x y : Fin n → ℚ_[p]) :
    monomial a (fun j ↦ x j / y j) = monomial a x / monomial a y := by
  simp only [monomial, div_zpow, Finset.prod_div_distrib]

private theorem monomial_smul_one (d : ℤ) (x : Fin n → ℚ_[p]) (i : Fin n) :
    monomial ((d • (1 : Matrix (Fin n) (Fin n) ℤ)) i) x = x i ^ d := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- A square exponent matrix of nonzero determinant determines a phase-one point
from its row monomials. -/
theorem eq_of_monomial_rows_eq (hp : Odd p) (B : Matrix (Fin n) (Fin n) ℤ)
    (hdet : B.det ≠ 0) {x y : Fin n → ℚ_[p]}
    (hx : ∀ j, PhaseOne (x j)) (hy : ∀ j, PhaseOne (y j))
    (hrows : ∀ k, monomial (B k) x = monomial (B k) y) : x = y := by
  let z : Fin n → ℚ_[p] := fun j ↦ x j / y j
  have hz (j : Fin n) : PhaseOne (z j) := (hx j).div (hy j)
  have hkernel (k : Fin n) : monomial (B k) z = 1 := by
    change monomial (B k) (fun j ↦ x j / y j) = 1
    rw [monomial_div, hrows]
    exact div_self (Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hy j).1)
  have hp2 : 2 < p := by
    have hprime := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := hp
    omega
  funext i
  have hpow : z i ^ B.det = 1 := by
    calc
      z i ^ B.det = monomial ((B.adjugate * B) i) z := by
        rw [Matrix.adjugate_mul]
        exact (monomial_smul_one B.det z i).symm
      _ = monomial (B.adjugate i) (fun k ↦ monomial (B k) z) :=
        (monomial_matrix_mul B.adjugate B z (fun j ↦ (hz j).1) i).symm
      _ = 1 := by
        change (∏ k, monomial (B k) z ^ B.adjugate i k) = 1
        simp [hkernel]
  have hnat : z i ^ B.det.natAbs = 1 := by
    rcases B.det.natAbs_eq with h | h
    · rw [← zpow_natCast, ← h]
      exact hpow
    · rw [← zpow_natCast, ← neg_neg (B.det.natAbs : ℤ), ← h, zpow_neg, hpow, inv_one]
  obtain ⟨_, e, t, ht, hzi⟩ := hz i
  have hone := phase_one_eq_one_of_pow_eq_one hp2 ht hzi (Int.natAbs_pos.mpr hdet) hnat
  exact (div_eq_one_iff_eq (hy i).1).mp hone

/-- A square row minor of nonzero determinant suffices for a rectangular exponent map. -/
theorem eq_of_monomial_rows_eq_of_minor (hp : Odd p)
    (A : Matrix (Fin m) (Fin n) ℤ) (row : Fin n → Fin m)
    (hdet : (A.submatrix row id).det ≠ 0) {x y : Fin n → ℚ_[p]}
    (hx : ∀ j, PhaseOne (x j)) (hy : ∀ j, PhaseOne (y j))
    (hrows : ∀ k, monomial (A k) x = monomial (A k) y) : x = y :=
  eq_of_monomial_rows_eq hp (A.submatrix row id) hdet hx hy (fun i ↦ hrows (row i))

end LocalFewnomial
