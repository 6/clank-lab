import Defant1243.Recurrence
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset PowerSeries
open scoped BigOperators PowerSeries

namespace Defant1243

noncomputable section

private abbrev Series := PowerSeries ℚ
private abbrev x : Series := X

private def catalanRat : Series := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private lemma coeff_catalanRat (n : ℕ) : coeff n catalanRat = (catalan n : ℚ) := by
  simp [catalanRat, coeff_map]

private lemma catalanRat_eq : catalanRat ^ 2 * x + 1 = catalanRat := by
  simpa only [catalanRat, map_add, map_mul, map_pow, map_one, PowerSeries.map_X]
    using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one

private def evenDegrees : Series →ₐ[ℚ] Series := PowerSeries.expand 2 (by decide)

private lemma evenDegrees_X : evenDegrees x = x ^ 2 := PowerSeries.expand_X 2 (by decide)

private lemma coeff_evenDegrees (f : Series) (n : ℕ) :
    coeff (2 * n) (evenDegrees f) = coeff n f := by
  exact PowerSeries.coeff_expand_mul 2 (by decide) f n

-- The small root of the height recurrence satisfies u = x(1 + u²).
private def u : Series := x * evenDegrees catalanRat

private lemma u_sq : u ^ 2 + 1 = evenDegrees catalanRat := by
  have h := congrArg evenDegrees catalanRat_eq
  simp only [map_add, map_mul, map_one, map_pow, evenDegrees_X] at h
  rw [u, mul_pow, mul_comm (x ^ 2)]
  exact h

private lemma u_eq : x * (1 + u ^ 2) = u := by
  rw [add_comm, u_sq, u]

private lemma coeff_zero_x_mul (f : Series) : coeff 0 (x * f) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]

-- The Catalan equation and its derivative give the central binomial series.
private def central : Series := catalanRat + x * (d⁄dX catalanRat)

private lemma central_identity : (1 - 2 * x * catalanRat) * central = 1 := by
  have h := congrArg (fun f : Series => d⁄dX f) catalanRat_eq
  simp only [map_add, Derivation.leibniz, derivative_pow, derivative_X, derivative_one,
    smul_eq_mul, mul_one, add_zero, mul_comm] at h
  unfold central
  linear_combination -x * h - catalanRat_eq

private lemma coeff_central (n : ℕ) : coeff n central = (n.centralBinom : ℚ) := by
  cases n with
  | zero =>
    rw [central, map_add, coeff_zero_x_mul, coeff_catalanRat, catalan_zero, add_zero]
    norm_num [Nat.centralBinom]
  | succ n =>
    rw [central, map_add, coeff_succ_X_mul, coeff_derivative, coeff_catalanRat,
      ← succ_mul_catalan_eq_centralBinom]
    push_cast
    ring

private def heightOneSeries : Series := x * (1 + evenDegrees central) * C (1 / 2 : ℚ)

private lemma heightOneSeries_mul : heightOneSeries * (1 - u ^ 2) = x := by
  have h := congrArg evenDegrees central_identity
  simp only [map_mul, map_sub, map_one, map_ofNat, evenDegrees_X] at h
  have hu : x * u = x ^ 2 * evenDegrees catalanRat := by rw [u]; ring
  rw [mul_assoc (2 : Series), ← hu, ← mul_assoc (2 : Series)] at h
  have he : (u ^ 2 + 1) * (1 - 2 * x * u) = 1 - u ^ 2 := by
    linear_combination -2 * u * u_eq
  have hcentral : (1 - u ^ 2) * evenDegrees central = u ^ 2 + 1 := by
    rw [← he, mul_assoc, h, mul_one]
  have hhalf : (2 : Series) * C (1 / 2 : ℚ) = 1 := by
    rw [show (2 : Series) = C (2 : ℚ) by exact (map_ofNat (C (R := ℚ)) 2).symm, ← map_mul]
    norm_num
  unfold heightOneSeries
  calc
    x * (1 + evenDegrees central) * C (1 / 2 : ℚ) * (1 - u ^ 2) =
      x * (1 - u ^ 2 + (1 - u ^ 2) * evenDegrees central) * C (1 / 2 : ℚ) := by ring
    _ = x * (2 * C (1 / 2 : ℚ)) := by rw [hcentral]; ring
    _ = x := by rw [hhalf, mul_one]

private lemma coeff_heightOneSeries (k : ℕ) : coeff (2 * k + 1) heightOneSeries = (expected k : ℚ) := by
  rw [heightOneSeries, coeff_mul_C, coeff_succ_X_mul, map_add, coeff_evenDegrees, coeff_central,
    coeff_one]
  cases k with
  | zero => norm_num [expected, Nat.centralBinom]
  | succ k =>
    simp only [show 2 * (k + 1) ≠ 0 by omega, ite_false, zero_add, expected]
    have h : (k+1).centralBinom = 2 * (2*k+1).choose (k+1) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k+1) = (2*k+1)+1 by omega,
        Nat.choose_succ_succ', ← Nat.choose_symm_half]
      omega
    rw [h]
    push_cast
    ring

private def heightSeries (F : ℕ → ℕ → ℕ) (h : ℕ) : Series :=
  PowerSeries.mk fun n => (F n h : ℚ)

private lemma coeff_heightSeries (F : ℕ → ℕ → ℕ) (h n : ℕ) :
    coeff n (heightSeries F h) = (F n h : ℚ) := coeff_mk _ _

private lemma heightSeries_ground {F : ℕ → ℕ → ℕ}
    (hz : ∀ h, F 0 h = if h = 0 then 1 else 0) (hg : ∀ n, F (n+1) 0 = 0) :
    heightSeries F 0 = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_heightSeries, hz, coeff_one]
  | succ n => simp [coeff_heightSeries, hg, coeff_one]

private lemma heightSeries_B {A B : ℕ → ℕ → ℕ} (r : Recurrences A B) (h : ℕ) :
    heightSeries B h = u ^ h := by
  have step (j : ℕ) :
      heightSeries B (j+1) = x * (heightSeries B j + heightSeries B (j+2)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [coeff_heightSeries, r.zeroB, coeff_zero_x_mul]
    | succ n =>
      simp only [coeff_heightSeries, coeff_succ_X_mul, map_add, r.stepB, Nat.cast_add]
  have powerStep (j : ℕ) : u ^ (j+1) = x * (u ^ j + u ^ (j+2)) := by
    calc
      u ^ (j+1) = u ^ j * (x * (1 + u ^ 2)) := by rw [u_eq, pow_succ]
      _ = x * (u ^ j + u ^ (j+2)) := by rw [pow_add u j 2]; ring
  apply PowerSeries.ext
  intro n
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => rw [heightSeries_ground r.zeroB r.groundB, pow_zero]
    | succ j => rw [step j, powerStep j, coeff_zero_x_mul, coeff_zero_x_mul]
  | succ n ih =>
    cases h with
    | zero => rw [heightSeries_ground r.zeroB r.groundB, pow_zero]
    | succ j =>
      simp only [step j, powerStep j, coeff_succ_X_mul, map_add, ih]

-- The extra term at height h + 1, with B represented by powers of u.
private def source (h : ℕ) : Series :=
  ∑ ell ∈ range (h+2), if 2 ≤ ell then x ^ ell * u ^ (h+2-ell) else 0

private lemma coeff_source {A B : ℕ → ℕ → ℕ} (r : Recurrences A B) (n h : ℕ) :
    coeff n (source h) = (extra B n h : ℚ) := by
  let term (ell : ℕ) : ℚ :=
    if 2 ≤ ell ∧ ell < n ∧ ell ≤ h+1 then (B (n-ell) (h+2-ell) : ℚ) else 0
  let common := range (h+2) ∩ range (n+1)
  have left : ∑ ell ∈ common, term ell = ∑ ell ∈ range (h+2), term ell := by
    apply sum_subset inter_subset_left
    intro ell _ hout
    have hnot : ¬ ell < n := by
      intro hlt
      exact hout (mem_inter.mpr ⟨‹ell ∈ range (h+2)›, mem_range.mpr (by omega)⟩)
    simp [term, hnot]
  have right : ∑ ell ∈ common, term ell = ∑ ell ∈ range (n+1), term ell := by
    apply sum_subset inter_subset_right
    intro ell _ hout
    have hnot : ¬ ell ≤ h+1 := by
      intro hle
      exact hout (mem_inter.mpr ⟨mem_range.mpr (by omega), ‹ell ∈ range (n+1)›⟩)
    simp [term, hnot]
  rw [source, extra, map_sum, Nat.cast_sum]
  calc
    _ = ∑ ell ∈ range (h+2), term ell := by
      apply sum_congr rfl
      intro ell hell
      have hle : ell ≤ h+1 := Nat.le_of_lt_succ (mem_range.mp hell)
      by_cases htwo : 2 ≤ ell
      · rw [ite_eq_left htwo, coeff_X_pow_mul', ← heightSeries_B r]
        by_cases hlt : ell < n
        · simp [term, htwo, hlt, hle, hlt.le, coeff_heightSeries]
        · by_cases he : ell ≤ n
          · have hzero : n - ell = 0 := by omega
            have hpos : h+2-ell ≠ 0 := by omega
            simp [term, hlt, he, coeff_heightSeries, hzero, r.zeroB, hpos]
          · simp [term, hlt, he]
      · simp [term, htwo]
    _ = ∑ ell ∈ range (n+1), term ell := left.symm.trans right
    _ = _ := by
      apply sum_congr rfl
      intro ell _
      simp only [term, Nat.cast_ite, Nat.cast_zero]

private lemma source_succ (h : ℕ) : source (h+1) = u * source h + x ^ (h+2) * u := by
  unfold source
  rw [sum_range_succ, mul_sum]
  have hend : (if 2 ≤ h+2 then x ^ (h+2) * u ^ (h+1+2-(h+2)) else 0) =
      x ^ (h+2) * u := by
    simp [show 2 ≤ h+2 by omega, show h+1+2-(h+2) = 1 by omega]
  rw [hend]
  congr 1
  apply sum_congr rfl
  intro ell hell
  have hell' := mem_range.mp hell
  by_cases ht : 2 ≤ ell
  · rw [ite_eq_left ht, ite_eq_left ht, show h+1+2-ell = (h+2-ell)+1 by omega, pow_succ]
    ring
  · simp [ht]

private lemma source_identity (h : ℕ) : u * source h = x * (u ^ h - x ^ h) := by
  induction h with
  | zero => simp [source, sum_range_succ]
  | succ h ih =>
    calc
      u * source (h+1) = u * (u * source h) + x ^ (h+2) * u ^ 2 := by
        rw [source_succ]; ring
      _ = x * (u ^ (h+1) - x ^ (h+1)) := by
        rw [ih, pow_succ u h, pow_succ x h, pow_succ x (h+1), pow_succ x h]
        linear_combination (x ^ h * x) * u_eq

private lemma heightSeries_A_step {A B : ℕ → ℕ → ℕ} (r : Recurrences A B) (h : ℕ) :
    heightSeries A (h+1) = x * (heightSeries A h + heightSeries A (h+2) + source h) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_heightSeries, r.zeroA, coeff_zero_x_mul]
  | succ n =>
    simp only [coeff_heightSeries, coeff_succ_X_mul, map_add, coeff_source r,
      r.stepA, Nat.cast_add]

-- Iterating a shift by a series with zero constant term forces every coefficient to vanish.
private lemma vanish_of_heightShift {F : ℕ → Series} (step : ∀ h, F h = u * F (h+1)) :
    ∀ h, F h = 0 := by
  have vanish (n : ℕ) : ∀ h, coeff n (F h) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j
      rw [step j, u, mul_assoc]
      cases n with
      | zero => exact coeff_zero_x_mul _
      | succ n =>
        rw [coeff_succ_X_mul, coeff_mul]
        apply sum_eq_zero
        intro i hi
        have hsum := Finset.mem_antidiagonal.mp hi
        rw [ih i.2 (by omega) (j+1), mul_zero]
  intro h
  apply PowerSeries.ext
  intro n
  rw [vanish, map_zero]

-- Subtract u times the previous height to turn the recurrence into a shift.
private lemma heightSeries_A_one {A B : ℕ → ℕ → ℕ} (r : Recurrences A B) :
    heightSeries A 1 = heightOneSeries := by
  let d (h : ℕ) := heightSeries A (h+1) - u * heightSeries A h
  let model (h : ℕ) := heightOneSeries * u ^ h - u * x ^ h
  have dStep (h : ℕ) : d h = u * d (h+1) + u * source h := by
    dsimp [d]
    linear_combination (1 + u ^ 2) * heightSeries_A_step r h +
      (heightSeries A h + heightSeries A (h+2) + source h) * u_eq
  have modelStep (h : ℕ) : model h = u * model (h+1) + u * source h := by
    rw [source_identity]
    dsimp [model]
    rw [pow_succ u h, pow_succ x h]
    linear_combination u ^ h * heightOneSeries_mul + x ^ h * u_eq
  have same := vanish_of_heightShift (F := fun h => d h - model h) (by
    intro h
    rw [dStep h, modelStep h]
    ring) 0
  have h0 : heightSeries A 1 - u = heightOneSeries - u := by
    simpa only [d, model, pow_zero, mul_one, heightSeries_ground r.zeroA r.groundA]
      using sub_eq_zero.mp same
  exact sub_left_inj.mp h0

theorem extracts : Extracts := by
  intro A B r k
  have h := congrArg (coeff (2*k+1)) (heightSeries_A_one r)
  rw [coeff_heightSeries, coeff_heightOneSeries] at h
  exact_mod_cast h

end

end Defant1243
