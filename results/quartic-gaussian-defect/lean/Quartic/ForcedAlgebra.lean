import Quartic.SeedGeneric

/-! Symmetric covariance coordinates and the skew cancellation for the quartic moment. -/

namespace QuarticForced

open QuarticSeed MvPolynomial
open scoped BigOperators

private theorem upper_sum {ι A : Type*} [Fintype ι] [LinearOrder ι] [CommSemiring A]
    [upperF : Fintype {ij : ι × ι // ij.1 ≤ ij.2}]
    (f : ι × ι → A) (hsym : ∀ i j, f (i, j) = f (j, i)) :
    (∑ ij : {ij : ι × ι // ij.1 ≤ ij.2},
      (if ij.val.1 = ij.val.2 then 1 else 2) * f ij.val) = ∑ ij, f ij := by
  classical
  have hsub := Finset.sum_subtype (F := upperF) (p := fun ij : ι × ι => ij.1 ≤ ij.2)
    (Finset.univ.filter (fun ij : ι × ι => ij.1 ≤ ij.2))
    (fun x => by simp)
    (fun ij => (if ij.1 = ij.2 then 1 else 2) * f ij)
  rw [← hsub, Finset.sum_filter]
  have hswap :
      (∑ ij : ι × ι, if ij.1 < ij.2 then f ij else 0) =
        ∑ ij : ι × ι, if ¬ ij.1 ≤ ij.2 then f ij else 0 := by
    calc
      _ = ∑ ij : ι × ι, if ¬ ij.2 ≤ ij.1 then f (ij.2, ij.1) else 0 := by
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ _
        simp [not_le, hsym i j]
      _ = _ := Equiv.sum_comp (Equiv.prodComm ι ι) (fun ij => if ¬ ij.1 ≤ ij.2 then f ij else 0)
  calc
    _ = ∑ ij : ι × ι,
      ((if ij.1 ≤ ij.2 then f ij else 0) + (if ij.1 < ij.2 then f ij else 0)) := by
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ _
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hij.le, hij.ne, two_mul]
        · simp
        · simp [hji.not_ge, hji.not_gt]
    _ = _ := by
      rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      by_cases h : ij.1 ≤ ij.2 <;> simp [h]

/-- The off-diagonal factor of two turns the upper-triangular encoding back
into the full square of the linear mean. -/
theorem covariance_mean_square {n : ℕ} {R : Type*} [CommSemiring R] (μ : Fin n → R) :
    covarianceForm (fun ij : Covariance n => μ ij.val.1 * μ ij.val.2) =
      (∑ i, C (μ i) * phase i) ^ 2 := by
  let f (ij : Fin n × Fin n) : PhasePolynomial n R :=
    (C (μ ij.1) * phase ij.1) * (C (μ ij.2) * phase ij.2)
  calc
    _ = ∑ ij : Covariance n, (if ij.val.1 = ij.val.2 then 1 else 2) * f ij.val := by
      apply Finset.sum_congr rfl
      intro ij _
      simp only [covarianceMultiplicity, map_mul, f]
      split <;> ring
    _ = ∑ ij, f ij := upper_sum f fun i j => mul_comm _ _
    _ = _ := by
      simp only [Fintype.sum_prod_type, f, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

theorem covariance_add {n : ℕ} {R : Type*} [CommSemiring R]
    (q r : Covariance n → R) :
    covarianceForm (fun ij => q ij + r ij) = covarianceForm q + covarianceForm r := by
  simp only [covarianceForm, map_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem covariance_sum_smul {n : ℕ} {R ι : Type*} [CommSemiring R] [Fintype ι]
    (s : ι → R) (q : ι → Covariance n → R) :
    covarianceForm (fun ij => ∑ j, s j * q j ij) =
      ∑ j, C (s j) * covarianceForm (q j) := by
  simp only [covarianceForm, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A skew-symmetric matrix contributes zero to its quadratic pairing. -/
theorem skew_pairing_zero {ι A : Type*} [Fintype ι] [CommRing A] [IsDomain A]
    (htwo : (2 : A) ≠ 0) (s : ι → ι → A) (b : ι → A) (hs : ∀ i j, s j i = -s i j) :
    (∑ i, b i * ∑ j, s i j * b j) = 0 := by
  let p : A := ∑ i, b i * ∑ j, s i j * b j
  have hp : p = -p := by
    dsimp [p]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs i j]
    ring
  have hzero : 2 * p = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← hp, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left htwo

end QuarticForced
