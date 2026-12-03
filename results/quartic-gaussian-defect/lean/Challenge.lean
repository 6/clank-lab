import Quartic.Forced
import Quartic.Koszul
import Quartic.Support

open scoped ENat BigOperators
open QuarticDimension QuarticSeed QuarticSeed.Generic QuarticRange

/-- Krull dimension of the algebra of normalized moment coordinates. A row is a
degree-four exponent in (z,x); its coordinate is that coefficient of the
homogenized mixture polynomial divided by the sum of its component weights. -/
noncomputable abbrev normalizedMomentDimension (n k : ℕ) : WithBot ℕ∞ :=
  let coordinates (r : RowIndex n) : CoefficientField n k :=
    QuarticMinor.toRationalFunctions (mixture.coeff (Witness.exponents (rowAt n r))) /
      (∑ i, weight n k i)
  Order.krullDim {p : Ideal (Algebra.adjoin ℚ (Set.range coordinates)) // p.IsPrime}

/-- Normalized moments through degree four at every ARS-admissible count for n ≥ 944. -/
theorem quartic_dimension_in_range
    (geometry : GenericRankEqualsProjectiveDimension) (forced : ForcedSkewDirections)
    (transfer : BlockRankTransfer) (extract : BlockTangentExtraction)
    (n k : ℕ) (hn : 944 ≤ n) (hk : 0 < k) (hfit : k * (n + 2).choose 2 ≤ (n + 4).choose 4) :
    normalizedMomentDimension n k =
      ((k * (n + 2).choose 2 - 1 - (k - (n + 1)).choose 2 : ℕ) : ℕ∞) :=
  (C21_block geometry forced transfer extract hn ⟨hk, hfit⟩).2

/-- The defect-one diagonal for n ≥ 8. -/
theorem quartic_dimension_on_diagonal
    (geometry : GenericRankEqualsProjectiveDimension) (forced : ForcedSkewDirections)
    (seed : Witness.RecordedDeterminant) (products : HochsterLaksovQuadrics)
    (cubes : CubicExtensionByPolarization) (lift : FirstRayProjectionLift)
    (n : ℕ) (hn : 8 ≤ n) :
    normalizedMomentDimension n (n + 3) = (((n + 3) * (n + 2).choose 2 - 2 : ℕ) : ℕ∞) :=
  (C21_first_ray geometry forced seed products cubes lift n hn).2

example : 11 * (8 + 2).choose 2 - 2 = 493 := by decide
example : (943 + 3) * (943 + 4) / 12 = 74655 := by decide

/-- info: 'quartic_dimension_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quartic_dimension_in_range

/-- info: 'quartic_dimension_on_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quartic_dimension_on_diagonal

/-- info: 'QuarticForced.skew_directions_in_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuarticForced.skew_directions_in_kernel
