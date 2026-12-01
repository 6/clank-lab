import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Reduction of every positive moment to the first d, with integral coefficients. -/

namespace LocalFewnomial

open Polynomial
open scoped BigOperators

/-- All nodes use the same polynomial remainder, even when nodes repeat. -/
theorem positive_power_reduction {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (node : Fin d → R) (k : ℕ) :
    ∃ c : Fin d → R, ∀ i, node i ^ (k + 1) = ∑ j, c j * node i ^ (j.val + 1) := by
  classical
  by_cases hd : d = 0
  · subst d
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let P : R[X] := ∏ i, (X - C (node i))
  have hmonic : P.Monic := monic_prod_X_sub_C node Finset.univ
  have hdegree : P.natDegree = d := by
    dsimp [P]
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (node i))]
    simp
  have hne : P ≠ 1 := by
    intro h
    apply hd
    simpa [h] using hdegree.symm
  let rem : R[X] := X ^ k %ₘ P
  have hrem : rem.natDegree < d := hdegree ▸ natDegree_modByMonic_lt _ hmonic hne
  refine ⟨fun j ↦ rem.coeff j.val, fun i ↦ ?_⟩
  have hroot : eval (node i) P = 0 := by
    dsimp [P]
    rw [eval_prod]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (by simp)
  have he : eval (node i) rem = node i ^ k := by
    have h := congrArg (eval (node i)) (modByMonic_add_div (X ^ k) P)
    simpa [rem, eval_add, eval_mul, hroot] using h
  calc
    node i ^ (k + 1) = eval (node i) rem * node i := by rw [he, pow_succ]
    _ = (∑ j : Fin d, rem.coeff j.val * node i ^ j.val) * node i := by
      rw [eval_eq_sum_range' hrem]
      exact congrArg (fun a : R ↦ a * node i)
        (Fin.sum_univ_eq_sum_range (fun t ↦ rem.coeff t * node i ^ t) d).symm
    _ = _ := by simp [Finset.sum_mul, pow_succ, mul_assoc]


/-- An arbitrary weighting over an extension ring preserves the same integral recurrence. -/
theorem positive_moment_reduction {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    (φ : R →+* S) {d : ℕ} (node : Fin d → R) (weight : Fin d → S) (k : ℕ) :
    ∃ c : Fin d → R, ∑ i, weight i * (φ (node i)) ^ (k + 1) =
      ∑ j, φ (c j) * ∑ i, weight i * (φ (node i)) ^ (j.val + 1) := by
  obtain ⟨c, hc⟩ := positive_power_reduction node k
  refine ⟨c, ?_⟩
  have hz (i : Fin d) : (φ (node i)) ^ (k + 1) =
      ∑ j, φ (c j) * (φ (node i)) ^ (j.val + 1) := by
    simpa using congrArg φ (hc i)
  calc
    _ = ∑ i, ∑ j, weight i * (φ (c j) * (φ (node i)) ^ (j.val + 1)) := by
      simp only [hz, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ac_rfl


/-- Removing the common factor q^(k+1-d) leaves an integral linear combination
of the first d scaled moments.  This remains valid for colliding nodes. -/
theorem scaled_moment_reduction {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    (φ : R →+* S) (q : R) {d : ℕ} (node : Fin d → R) (weight : Fin d → S)
    (k : ℕ) (hk : d ≤ k + 1) :
    ∃ c : Fin d → R, ∑ i, weight i * (φ (q * node i)) ^ (k + 1) =
      φ q ^ (k + 1 - d) * ∑ j, φ (c j) * ∑ i, weight i * (φ (q * node i)) ^ (j.val + 1) := by
  obtain ⟨c, hc⟩ := positive_moment_reduction φ node weight k
  have hsum (r : ℕ) : ∑ i, weight i * (φ (q * node i)) ^ r =
      φ q ^ r * ∑ i, weight i * (φ (node i)) ^ r := by
    simp only [map_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl
  refine ⟨fun j ↦ c j * q ^ (d - (j.val + 1)), ?_⟩
  simp only [hsum]
  simp only [map_mul, map_pow]
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : k + 1 = (k + 1 - d) + (d - (j.val + 1)) + (j.val + 1) := by
    have := j.isLt
    omega
  have hp : φ q ^ (k + 1) =
      φ q ^ (k + 1 - d) * φ q ^ (d - (j.val + 1)) * φ q ^ (j.val + 1) := by
    simpa only [← pow_add] using congrArg (fun a : ℕ ↦ φ q ^ a) he
  rw [hp]
  ring

/-- Cancellation in the first d weighted moments controls every later p-adic moment. -/
theorem padic_scaled_moment_bound {p d : ℕ} [Fact p.Prime]
    (node : Fin d → ℤ_[p]) (weight : Fin d → ℚ_[p]) (k : ℕ) (hk : d ≤ k + 1)
    (A : ℝ) (hA : 0 ≤ A)
    (hfirst : ∀ j : Fin d, ‖∑ i, weight i * ((p : ℚ_[p]) * (PadicInt.Coe.ringHom (node i))) ^ (j.val + 1)‖ ≤ A) :
    ‖∑ i, weight i * ((p : ℚ_[p]) * (PadicInt.Coe.ringHom (node i))) ^ (k + 1)‖ ≤
      ‖(p : ℚ_[p])‖ ^ (k + 1 - d) * A := by
  obtain ⟨c, hc⟩ := scaled_moment_reduction PadicInt.Coe.ringHom (p : ℤ_[p]) node weight k hk
  simp only [map_mul, map_natCast] at hc
  rw [hc, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one (c j))).trans (hfirst j)


/-- The gain of k-d powers of p is strictly greater than the loss from dividing by k. -/
theorem norm_gain_gt_log_denominator {p d k : ℕ} [hp : Fact p.Prime] (hk : 2 * d < k) :
    ‖(p : ℚ_[p])‖ ^ (k - d) < ‖(k : ℚ_[p])‖ := by
  have two_mul_le_pow (v : ℕ) : 2 * (v + 1) ≤ 2 ^ (v + 1) := by
    induction v with
    | zero => decide
    | succ v ih =>
      rw [pow_succ (2 : ℕ) (v + 1)]
      omega
  have htwo : 2 * (k - d) ≤ 2 ^ (k - d) := by
    cases h : k - d with
    | zero => simp
    | succ v => exact two_mul_le_pow v
  have hpow : k < p ^ (k - d) :=
    calc
      k < 2 * (k - d) := by omega
      _ ≤ 2 ^ (k - d) := htwo
      _ ≤ p ^ (k - d) := Nat.pow_le_pow_left hp.out.two_le _
  have hnd : ¬ (↑(p ^ (k - d)) : ℤ) ∣ (k : ℤ) := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) hpow
  have hq := lt_of_not_ge (mt (padicNorm.dvd_iff_norm_le (p := p) (n := k - d) (z := (k : ℤ))).mpr hnd)
  calc
    ‖(p : ℚ_[p])‖ ^ (k - d) = (((p : ℚ) ^ (-(k - d : ℕ) : ℤ) : ℚ) : ℝ) := by
      simp [zpow_neg, inv_pow]
    _ < (padicNorm p (k : ℚ) : ℝ) := by exact_mod_cast hq
    _ = ‖(k : ℚ_[p])‖ := by rw [← Padic.eq_padicNorm]; norm_cast

/-- Beyond twice the node count, a divided moment has norm strictly below every
positive common upper bound A for the first d undivided moments. -/
theorem padic_divided_moment_cutoff {p d : ℕ} [Fact p.Prime]
    (node : Fin d → ℤ_[p]) (weight : Fin d → ℚ_[p]) (k : ℕ) (hk : 2 * d < k + 1)
    (A : ℝ) (hA : 0 < A)
    (hfirst : ∀ j : Fin d, ‖∑ i, weight i * ((p : ℚ_[p]) * (PadicInt.Coe.ringHom (node i))) ^ (j.val + 1)‖ ≤ A) :
    ‖(∑ i, weight i * ((p : ℚ_[p]) * (PadicInt.Coe.ringHom (node i))) ^ (k + 1)) /
      ((k + 1 : ℕ) : ℚ_[p])‖ < A := by
  have hscale := padic_scaled_moment_bound node weight k (by omega) A hA.le hfirst
  have hnorm := norm_gain_gt_log_denominator (p := p) hk
  have hpos : 0 < ‖((k + 1 : ℕ) : ℚ_[p])‖ := (pow_nonneg (norm_nonneg _) _).trans_lt hnorm
  rw [norm_div, div_lt_iff₀ hpos]
  exact hscale.trans_lt (by simpa [mul_comm] using mul_lt_mul_of_pos_right hnorm hA)

end LocalFewnomial
