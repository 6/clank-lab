import Quartic.Range
import Quartic.ColumnCount
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Order.KrullDimension

import Mathlib.RingTheory.Ideal.Prime

open scoped ENat

/-! Conditional assembly of the projective dimension statement.

The Jacobian is the actual unrestricted-weight Gaussian coefficient Jacobian.
The algebraic-geometric and structural hypotheses below say which parts of
the proof are still supplied by the written proof. -/

namespace QuarticDimension

open QuarticSeed QuarticSeed.Generic QuarticRange
open scoped BigOperators

noncomputable section

abbrev CoefficientField (n k : ℕ) := QuarticMinor.RationalFunctions (Parameter n k)
abbrev TangentSpace (n k : ℕ) := ColumnIndex n k → CoefficientField n k
abbrev JacobianKernel (n k : ℕ) := LinearMap.ker (jacobian n k).mulVecLin
abbrev Form (n k : ℕ) := MvPolynomial (Fin n) (CoefficientField n k)
abbrev SkewMatrix (n k : ℕ) := Matrix (Fin k) (Fin k) (CoefficientField n k)

def genericCoordinate (n k : ℕ) (i : Fin k) (slot : Slot n) : CoefficientField n k :=
  QuarticMinor.toRationalFunctions (MvPolynomial.X (i, slot))

def mean (n k : ℕ) (i : Fin k) (j : Fin n) : CoefficientField n k :=
  genericCoordinate n k i (.mean j)

def weight (n k : ℕ) (i : Fin k) : CoefficientField n k :=
  genericCoordinate n k i .weight

def shiftedCovarianceEntry (n k : ℕ) (i : Fin k) (ab : Covariance n) :
    CoefficientField n k :=
  genericCoordinate n k i (.covariance ab) + mean n k i ab.1.1 * mean n k i ab.1.2

/-- Matrices satisfying Sᵀ = −S and annihilating the constant and mean columns. -/
def skewSpace (n k : ℕ) : Submodule (CoefficientField n k) (SkewMatrix n k) where
  carrier := {S | (∀ i j, S j i = -S i j) ∧ (∀ i, ∑ j, S i j = 0) ∧
    (∀ i a, ∑ j, S i j * mean n k j a = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro S T ⟨hS, hS₀, hS₁⟩ ⟨hT, hT₀, hT₁⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change S j i + T j i = -(S i j + T i j)
      rw [hS i j, hT i j, neg_add]
    · intro i
      change (∑ j, (S i j + T i j)) = 0
      simp [Finset.sum_add_distrib, hS₀, hT₀]
    · intro i a
      change (∑ j, (S i j + T i j) * mean n k j a) = 0
      simp [add_mul, Finset.sum_add_distrib, hS₁, hT₁]
  smul_mem' := by
    rintro c S ⟨hS, hS₀, hS₁⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change c * S j i = -(c * S i j)
      rw [hS i j, mul_neg]
    · intro i
      change (∑ j, c * S i j) = 0
      rw [← Finset.mul_sum, hS₀, mul_zero]
    · intro i a
      change (∑ j, (c * S i j) * mean n k j a) = 0
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hS₁, mul_zero]

def skewDirectionAt (n k : ℕ) (S : SkewMatrix n k) (p : Parameter n k) :
    CoefficientField n k :=
  match p with
  | (_, .weight) => 0
  | (_, .mean _) => 0
  | (i, .covariance ab) =>
    (weight n k i)⁻¹ * ∑ j, S i j * shiftedCovarianceEntry n k j ab

/-- The covariance variation W⁻¹ S B in the actual Jacobian column order.
The weight and mean variations vanish. The ordinary symmetric covariance
coordinate divides out the off-diagonal multiplicity in the polynomial B. -/
def skewDirections (n k : ℕ) : skewSpace n k →ₗ[CoefficientField n k] TangentSpace n k where
  toFun S j := skewDirectionAt n k S (columnAt n k j)
  map_add' S T := by
    funext j
    change skewDirectionAt n k (S.val + T.val) (columnAt n k j) =
      skewDirectionAt n k S.val (columnAt n k j) +
        skewDirectionAt n k T.val (columnAt n k j)
    obtain ⟨i, s⟩ := columnAt n k j
    cases s <;>
      simp [skewDirectionAt, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c S := by
    funext j
    change skewDirectionAt n k (c • S.val) (columnAt n k j) =
      c * skewDirectionAt n k S.val (columnAt n k j)
    obtain ⟨i, s⟩ := columnAt n k j
    cases s <;>
      simp [skewDirectionAt, mul_assoc, ← Finset.mul_sum, mul_left_comm]

def linearMean (n k : ℕ) (i : Fin k) : Form n k :=
  ∑ a, MvPolynomial.C (mean n k i a) * MvPolynomial.X a

def quadraticFromEntries {n k : ℕ} (q : Covariance n → CoefficientField n k) : Form n k :=
  ∑ ab, (covarianceMultiplicity ab : Form n k) * MvPolynomial.C (q ab) *
    (MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2)

def shiftedCovariance (n k : ℕ) (i : Fin k) : Form n k :=
  quadraticFromEntries (shiftedCovarianceEntry n k i)

def linearProducts (n k : ℕ) (ia : Fin k × Fin n) : Form n k :=
  shiftedCovariance n k ia.1 * MvPolynomial.X ia.2

def cubicColumns (n k : ℕ) : (Fin k × Fin n) ⊕ Fin k → Form n k :=
  Sum.elim (linearProducts n k)
    (fun i => (linearMean n k i) ^ 3)

/-- The five unrestricted generic polynomial rank conditions supplied by the
block witnesses, strand reconstruction, inclusion of unused variables and
restriction to the chosen subset of the generators. -/
structure BlockPolynomialRanks (n k : ℕ) : Prop where
  independent_quadrics : LinearIndependent (CoefficientField n k) (shiftedCovariance n k)
  independent_linear_products : LinearIndependent (CoefficientField n k)
    (linearProducts n k)
  quadratic_relations (u : Fin k → Covariance n → CoefficientField n k)
      (h : (∑ i, shiftedCovariance n k i * quadraticFromEntries (u i)) = 0) :
    ∃ S : SkewMatrix n k, (∀ i j, S j i = -S i j) ∧
      ∀ i, quadraticFromEntries (u i) =
        ∑ j, MvPolynomial.C (S i j) * shiftedCovariance n k j
  independent_cubic_columns : LinearIndependent (CoefficientField n k) (cubicColumns n k)
  quartic_means_mod_ideal (u : Fin k → Covariance n → CoefficientField n k)
      (h : Fin k × Fin n → CoefficientField n k)
      (relation : (∑ ia, MvPolynomial.C (h ia) *
        ((linearMean n k ia.1) ^ 3 * MvPolynomial.X ia.2)) =
          ∑ i, shiftedCovariance n k i * quadraticFromEntries (u i)) :
    h = 0

def BlockRankTransfer : Prop :=
  ∀ n k, 0 < k → k ≤ blockCapacity n → BlockPolynomialRanks n k

/-- Coefficient extraction in degrees four and three forces every relation
to be the image of a skew matrix that annihilates the affine mean frame. -/
def BlockTangentExtraction : Prop :=
  ∀ n k, BlockPolynomialRanks n k →
    JacobianKernel n k ≤ LinearMap.range (skewDirections n k)

/-- The frame-rank calculation and the identity Bᵀ S B = 0 give the
independent forced tangent directions whenever the full B frame can have
row rank k. -/
structure ForcedSkewDirections : Prop where
  skew_dimension (n k : ℕ) :
    Module.finrank (CoefficientField n k) (skewSpace n k) = forcedDefect n k
  injective (n k : ℕ) (hk : k ≤ parameters n) : Function.Injective (skewDirections n k)
  in_kernel (n k : ℕ) :
    LinearMap.range (skewDirections n k) ≤ JacobianKernel n k

/-- Coordinate functions of the actual chart in which the zeroth raw moment
is one. Homogenized fourth moment coefficients differ from raw moments by
invertible multinomial factors. -/
def normalizedCoefficient (n k : ℕ) (r : RowIndex n) : CoefficientField n k :=
  QuarticMinor.toRationalFunctions
    (mixture.coeff (Witness.exponents (rowAt n r))) / (∑ i, weight n k i)

/-- The coordinate ring of the closure of the normalized image, as the
subalgebra generated by the normalized homogeneous coefficients. -/
def normalizedCoordinateRing (n k : ℕ) : Subalgebra ℚ (CoefficientField n k) :=
  Algebra.adjoin ℚ (Set.range (normalizedCoefficient n k))

/-- Dimension of the projective image from its affine chart with nonzero
zeroth moment, using the prime-ideal order of its coordinate ring. -/
def projectiveDimension (n k : ℕ) : WithBot ℕ∞ :=
  Order.krullDim {p : Ideal (normalizedCoordinateRing n k) // p.IsPrime}

/-- The characteristic-zero generic rank theorem and removal of the scaling
coordinate by the chart where the sum of weights is one. -/
def GenericRankEqualsProjectiveDimension : Prop :=
  ∀ n k, 0 < k →
    ∃ d : ℕ, projectiveDimension n k = (d : ℕ∞) ∧ (jacobian n k).rank = d + 1

/-- The degree-two injective case of Hochster–Laksov (1987), restated by
Migliore and Miró-Roig in Proposition 2.1 (2003, DOI 10.1016/S0022-4049(02)00314-6).
Over an infinite field, products of general degree-d forms with the variables
have maximal rank. The shifted covariances are general quadrics over a
rational function field over ℚ. The accompanying threshold checker finds
ranks 120 and 120 at n = 8, 162 and 165 at n = 9, and 360 and 364 at n = 12.
The component counts appear in the check descriptions. -/
def HochsterLaksovQuadrics : Prop :=
  ∀ n k, 0 < n → 0 < k → k * n ≤ (n + 2).choose 3 →
    LinearIndependent (CoefficientField n k) (linearProducts n k)

/-- Polarization supplies enough cubes in the cubic quotient, and generic
choices of the means give simultaneous independence. -/
def CubicExtensionByPolarization : Prop :=
  ∀ n k, k * (n + 1) ≤ (n + 2).choose 3 →
    LinearIndependent (CoefficientField n k) (linearProducts n k) →
    LinearIndependent (CoefficientField n k) (cubicColumns n k)

/-- Lift using the cubic projection, then the remaining y-degree projections,
at the new component with mean y and covariance y². -/
def FirstRayProjectionLift : Prop :=
  ∀ n, 8 ≤ n →
    LinearIndependent (CoefficientField n (n + 3)) (cubicColumns n (n + 3)) →
    nullity (n + 1) ((n + 1) + 3) ≤ nullity n (n + 3)

private theorem range_dimension (n k : ℕ) (hk : k ≤ parameters n)
    (h : ForcedSkewDirections) :
    Module.finrank (CoefficientField n k) (LinearMap.range (skewDirections n k)) =
      forcedDefect n k := by
  exact (LinearEquiv.ofInjective (skewDirections n k) (h.injective n k hk)).finrank_eq.symm.trans
    (h.skew_dimension n k)

theorem forced_lower_bound (n k : ℕ) (hk : k ≤ parameters n) (h : ForcedSkewDirections) :
    forcedDefect n k ≤ nullity n k := by
  rw [nullity_eq_finrank_ker, ← range_dimension n k hk h]
  exact Submodule.finrank_mono (h.in_kernel n k)

theorem block_nullity (n k : ℕ) (hk : k ≤ parameters n) (h : ForcedSkewDirections)
    (ranks : BlockPolynomialRanks n k) (extract : BlockTangentExtraction) :
    nullity n k = forcedDefect n k := by
  rw [nullity_eq_finrank_ker, ← range_dimension n k hk h]
  change Module.finrank (CoefficientField n k) (JacobianKernel n k) = _
  rw [le_antisymm (extract n k ranks) (h.in_kernel n k)]

theorem dimension_of_nullity
    (geometry : GenericRankEqualsProjectiveDimension)
    {n k d : ℕ} (hk : 0 < k) (h : nullity n k = d) :
    projectiveDimension n k = ((k * parameters n - 1 - d : ℕ) : ℕ∞) := by
  obtain ⟨dimension, hd, hr⟩ := geometry n k hk
  have hrank := LinearMap.finrank_range_add_finrank_ker (jacobian n k).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  change (jacobian n k).rank + _ = _ at hrank
  rw [← nullity_eq_finrank_ker, hr, columns_length n k, h] at hrank
  change dimension + 1 + d = k * parameters n at hrank
  rw [hd, show dimension = k * parameters n - 1 - d by omega]

theorem C21_block
    (geometry : GenericRankEqualsProjectiveDimension)
    (forced : ForcedSkewDirections) (transfer : BlockRankTransfer) (extract : BlockTangentExtraction)
    {n k : ℕ} (hn : 944 ≤ n) (ha : Admissible n k) :
    nullity n k = (k - (n + 1)).choose 2 ∧
      projectiveDimension n k =
        ((k * (n + 2).choose 2 - 1 - (k - (n + 1)).choose 2 : ℕ) : ℕ∞) := by
  have h := block_nullity n k (components_le_parameters ha) forced
    (transfer n k ha.1 (block_capacity_of_admissible n k hn ha)) extract
  exact ⟨h, dimension_of_nullity geometry ha.1 h⟩

theorem C21_first_ray
    (geometry : GenericRankEqualsProjectiveDimension)
    (forced : ForcedSkewDirections) (seed : Witness.RecordedDeterminant)
    (products : HochsterLaksovQuadrics) (cubes : CubicExtensionByPolarization)
    (lift : FirstRayProjectionLift)
    (n : ℕ) (hn : 8 ≤ n) :
    nullity n (n + 3) = 1 ∧
      projectiveDimension n (n + 3) = (((n + 3) * (n + 2).choose 2 - 2 : ℕ) : ℕ∞) := by
  have h : nullity n (n + 3) = 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlower (m : ℕ) (hm : 8 ≤ m) : 1 ≤ nullity m (m + 3) := by
      have h := forced_lower_bound m (m + 3)
        (components_le_parameters (first_ray_admissible m hm)) forced
      simpa [forcedDefect, show m + 3 - (m + 1) = 2 by omega] using h
    have hupper : nullity (8 + t) (8 + t + 3) ≤ 1 := by
      induction t with
      | zero => exact seed_nullity_le_one seed
      | succ t ih =>
        have hs : 8 ≤ 8 + t := by omega
        let m := 8 + t
        have room := first_ray_cubic_room m hs
        have smaller : (m + 3) * m ≤ (m + 2).choose 3 :=
          (Nat.mul_le_mul_left (m + 3) (by omega)).trans room
        have hind := cubes m (m + 3) room (products m (m + 3) (by omega) (by omega) smaller)
        exact (lift m hs hind).trans (ih (by omega))
    exact le_antisymm hupper (hlower (8 + t) (by omega))
  refine ⟨h, ?_⟩
  have hp := dimension_of_nullity geometry (by omega) h
  unfold parameters at hp
  rw [show (n + 3) * (n + 2).choose 2 - 1 - 1 = (n + 3) * (n + 2).choose 2 - 2 by omega] at hp
  exact hp

end

end QuarticDimension
