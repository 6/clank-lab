import Quartic.ForcedAlgebra
import Quartic.Dimension
import Lean.Elab.Tactic.Delta

/-! Explicit covariance directions in the kernel of the generic quartic Jacobian. -/

namespace QuarticForced

open QuarticSeed QuarticSeed.Generic QuarticDimension MvPolynomial QuarticMinor
open scoped BigOperators

noncomputable section

abbrev Homogeneous (n k : ℕ) := PhasePolynomial n (CoefficientField n k)

private def linearPart {n k : ℕ} (i : Fin k) : Homogeneous n k :=
  ∑ a, C (mean n k i a) * phase a

/-- The full homogeneous quadratic \(B_i=a_i^2+q_i\) in the written proof. -/
def affineSquare {n k : ℕ} (i : Fin k) : Homogeneous n k :=
  (meanForm (mean n k i)) ^ 2 +
    covarianceForm (fun ab => genericCoordinate n k i (.covariance ab))

private def shifted {n k : ℕ} (i : Fin k) : Homogeneous n k :=
  covarianceForm (shiftedCovarianceEntry n k i)

private theorem affineSquare_eq {n k : ℕ} (i : Fin k) :
    affineSquare (n := n) i = (X 0)^2 + 2 * X 0 * linearPart i + shifted i := by
  unfold shifted shiftedCovarianceEntry affineSquare meanForm
  rw [covariance_add, covariance_mean_square]
  unfold linearPart
  ring

private theorem to_field_injective (n k : ℕ) :
    Function.Injective (toRationalFunctions (σ := Parameter n k)) :=
  (IsFractionRing.injective (MvPolynomial (Parameter n k) ℚ) (CoefficientField n k)).comp
    (MvPolynomial.map_injective _ Int.cast_injective)

private theorem skew_weight_nonzero {n k : ℕ} (i : Fin k) : weight n k i ≠ 0 := by
  simpa only [weight, genericCoordinate, map_zero] using
    (to_field_injective n k).ne (MvPolynomial.X_ne_zero ((i, .weight) : Parameter n k))

private theorem C_smul_linearPart_zero {n k : ℕ} (S : skewSpace n k) (i : Fin k) :
    ∑ j, C (S.val i j) * linearPart j = (0 : Homogeneous n k) := by
  simp only [linearPart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp_rw [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum, S.property.2.2 i a, map_zero, zero_mul]

private theorem shifted_action {n k : ℕ} (S : skewSpace n k) (i : Fin k) :
    ∑ j, C (S.val i j) * shifted j = ∑ j, C (S.val i j) * affineSquare j := by
  simp_rw [affineSquare_eq, mul_add, Finset.sum_add_distrib]
  have hc : (∑ j, C (S.val i j) * (X 0)^2) = (0 : Homogeneous n k) := by
    rw [← Finset.sum_mul, ← map_sum, S.property.2.1 i, map_zero, zero_mul]
  have hl : (∑ j, C (S.val i j) * (2 * X 0 * linearPart j)) = (0 : Homogeneous n k) := by
    calc
      _ = (2 * X 0) * ∑ j, C (S.val i j) * linearPart j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [C_smul_linearPart_zero, mul_zero]
  rw [hc, hl, zero_add, zero_add]

private theorem covariance_column {n k : ℕ} (i : Fin k) (ab : Covariance n)
    (α : Fin (n + 1) →₀ ℕ) :
    toRationalFunctions (jacobianEntry α (i, .covariance ab)) =
      (6 * C (weight n k i) * (covarianceMultiplicity ab : Homogeneous n k) *
        phase ab.val.1 * phase ab.val.2 * affineSquare i).coeff α := by
  rw [symbolic_column, ← coeff_map]
  run_tac
    Lean.Elab.Tactic.deltaTarget #[Lean.mkPrivateNameCore `Quartic.Seed `QuarticSeed.a,
      Lean.mkPrivateNameCore `Quartic.Seed `QuarticSeed.q,
      Lean.mkPrivateNameCore `Quartic.Seed `QuarticSeed.w]
  simp [affineSquare, weight, mean, genericCoordinate, meanForm, covarianceForm, phase,
    map_sum, map_mul]

private def slotEquiv (n : ℕ) : Slot n ≃ Unit ⊕ Fin n ⊕ Covariance n where
  toFun
    | .weight => .inl ()
    | .mean a => .inr (.inl a)
    | .covariance ab => .inr (.inr ab)
  invFun
    | .inl _ => .weight
    | .inr (.inl a) => .mean a
    | .inr (.inr ab) => .covariance ab
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (⟨⟩ | (a | ab)) <;> rfl

private def columnEquiv (n k : ℕ) : ColumnIndex n k ≃ Parameter n k :=
  Equiv.ofBijective (columnAt n k)
    ⟨(columns_nodup n k).injective_get, fun s => List.mem_iff_get.mp (column_mem s)⟩

private def columnSumEquiv (n k : ℕ) :
    ColumnIndex n k ≃ Fin k × (Unit ⊕ Fin n ⊕ Covariance n) :=
  (columnEquiv n k).trans (Equiv.prodCongr (Equiv.refl _) (slotEquiv n))

private def shiftedActionEntry {n k : ℕ} (S : skewSpace n k) (i : Fin k)
    (ab : Covariance n) : CoefficientField n k :=
  ∑ j, S.val i j * shiftedCovarianceEntry n k j ab

private def covarianceContribution {n k : ℕ} (S : skewSpace n k) (i : Fin k)
    (ab : Covariance n) : Homogeneous n k :=
  6 * affineSquare i *
    ((covarianceMultiplicity ab : Homogeneous n k) *
      C (shiftedActionEntry S i ab) * (phase ab.val.1 * phase ab.val.2))

private theorem covarianceContribution_eq {n k : ℕ} (S : skewSpace n k) (i : Fin k)
    (ab : Covariance n) (α : Fin (n + 1) →₀ ℕ) :
    toRationalFunctions (jacobianEntry α (i, .covariance ab)) *
        skewDirectionAt n k S.val (i, .covariance ab) =
      (covarianceContribution S i ab).coeff α := by
  rw [covariance_column, mul_comm]
  rw [← coeff_C_mul]
  unfold skewDirectionAt covarianceContribution shiftedActionEntry
  apply congrArg (fun p : Homogeneous n k => p.coeff α)
  simp only [map_mul]
  calc
    _ = (C (weight n k i) * C ((weight n k i)⁻¹)) *
        (6 * affineSquare i *
          ((covarianceMultiplicity ab : Homogeneous n k) *
            C (∑ j, S.val i j * shiftedCovarianceEntry n k j ab) *
            (phase ab.val.1 * phase ab.val.2))) := by
        ring
    _ = _ := by
      rw [← map_mul, mul_inv_cancel₀ (skew_weight_nonzero i), map_one, one_mul]

private theorem contribution_sum_zero {n k : ℕ} (S : skewSpace n k) :
    (∑ i, ∑ ab, covarianceContribution S i ab) = 0 := by
  simp only [covarianceContribution, ← Finset.mul_sum]
  change (∑ i, 6 * affineSquare i * covarianceForm (shiftedActionEntry S i)) = 0
  have haction (i : Fin k) : covarianceForm (shiftedActionEntry S i) =
      ∑ j, C (S.val i j) * affineSquare j :=
    (covariance_sum_smul (S.val i) (shiftedCovarianceEntry n k)).trans (shifted_action S i)
  simp_rw [haction]
  have htwo : (2 : Homogeneous n k) ≠ 0 := by
    have hi : (2 : ParameterPolynomial n k) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using
        (C_injective (Parameter n k) ℤ).ne (show (2 : ℤ) ≠ 0 by decide)
    have hbase : (2 : CoefficientField n k) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using (to_field_injective n k).ne hi
    simpa only [map_ofNat, map_zero] using
      (C_injective (Fin (n + 1)) (CoefficientField n k)).ne hbase
  have h := skew_pairing_zero htwo (fun i j => C (S.val i j) : Fin k → Fin k → Homogeneous n k)
    affineSquare (fun i j => by rw [S.property.1 i j, map_neg])
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, mul_zero]

/-- The explicit weighted covariance directions belong to the kernel in
the actual rectangular coefficient matrix. -/
theorem skew_directions_in_kernel (n k : ℕ) :
    LinearMap.range (skewDirections n k) ≤ JacobianKernel n k := by
  rintro v ⟨S, rfl⟩
  change (jacobian n k).mulVecLin (skewDirections n k S) = 0
  ext r
  let α := Witness.exponents (rowAt n r)
  change (∑ j, toRationalFunctions (jacobianEntry α (columnAt n k j)) *
    skewDirectionAt n k S.val (columnAt n k j)) = 0
  let g (p : Fin k × (Unit ⊕ Fin n ⊕ Covariance n)) : CoefficientField n k :=
    match p.2 with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr ab) => (covarianceContribution S p.1 ab).coeff α
  rw [Fintype.sum_equiv (columnSumEquiv n k) _ g]
  · simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, g, Finset.sum_const_zero, zero_add]
    have h := congrArg (fun p : Homogeneous n k => p.coeff α) (contribution_sum_zero S)
    have hzero : (0 : Homogeneous n k).coeff α = 0 := rfl
    simpa only [MvPolynomial.coeff_sum, hzero] using h
  · intro j
    change _ = g ((columnAt n k j).1, slotEquiv n (columnAt n k j).2)
    obtain ⟨i, s⟩ := columnAt n k j
    cases s with
    | weight => simp [skewDirectionAt, g, slotEquiv]
    | mean a => simp [skewDirectionAt, g, slotEquiv]
    | covariance ab => exact covarianceContribution_eq S i ab α

/-- Full row rank of the homogeneous quadratic frame makes the weighted
covariance map injective on the skew subspace. -/
theorem skew_directions_injective_of_independent (n k : ℕ)
    (hind : LinearIndependent (CoefficientField n k) (fun i : Fin k => affineSquare (n := n) (k := k) i)) :
    Function.Injective (skewDirections n k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro S hS
  have hentries (i : Fin k) (ab : Covariance n) : shiftedActionEntry S i ab = 0 := by
    let j := (columnEquiv n k).symm (i, .covariance ab)
    have hj : columnAt n k j = (i, .covariance ab) :=
      (columnEquiv n k).apply_symm_apply _
    have hz := congrFun hS j
    change skewDirectionAt n k S.val (columnAt n k j) = 0 at hz
    rw [hj] at hz
    change (weight n k i)⁻¹ * shiftedActionEntry S i ab = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (skew_weight_nonzero i))
  apply Subtype.ext
  funext i j
  change S.val i j = 0
  apply Fintype.linearIndependent_iff.mp hind (fun j => S.val i j) _ j
  simp_rw [MvPolynomial.smul_eq_C_mul]
  rw [← shifted_action]
  change (∑ j, C (S.val i j) * covarianceForm (shiftedCovarianceEntry n k j)) = 0
  rw [← covariance_sum_smul]
  change covarianceForm (shiftedActionEntry S i) = 0
  simp [covarianceForm, hentries]


/-- The two remaining frame statements suffice for all the forced lower bounds. -/
theorem forced_skew_directions_of_frame
    (hframe : ∀ n k, k ≤ QuarticRange.parameters n →
      LinearIndependent (CoefficientField n k)
        (fun i : Fin k => affineSquare (n := n) (k := k) i))
    (hdim : ∀ n k, Module.finrank (CoefficientField n k) (skewSpace n k) =
      QuarticRange.forcedDefect n k) :
    ForcedSkewDirections where
  skew_dimension := hdim
  injective n k hk := skew_directions_injective_of_independent n k (hframe n k hk)
  in_kernel := skew_directions_in_kernel

end

end QuarticForced
