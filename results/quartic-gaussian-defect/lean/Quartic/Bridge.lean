import Quartic.Coefficients
import Quartic.Projection

/-!
# From selected block coefficients to quotient independence

The numerical witness uses the entry formulas on the selected rows and
columns. The ideal rank bound is over the corresponding symbolic columns.
-/

namespace QuarticBridge

open QuarticCoefficients QuarticMinor QuarticProjection
open scoped Matrix

variable {E V : Type*} [DecidableEq V]
variable {m i n r : Type*} [Fintype m] [Fintype i] [Fintype n] [Fintype r] [DecidableEq r]

def idealColumn (tag : E × Monomial V) : Column E V := .ideal tag.1 tag.2

def meanColumn (tag : E × Option V) : Column E V :=
  match tag.2 with
  | none => .cube tag.1
  | some h => .shift tag.1 h

noncomputable def idealMatrix (S : Supports E V) (rows : m → Monomial V)
    (ideals : i → E × Monomial V) :
    Matrix m i (MvPolynomial (Parameter E V) ℤ) :=
  (parameterMatrix S).submatrix rows (idealColumn ∘ ideals)

noncomputable def meanMatrix (S : Supports E V) (rows : m → Monomial V)
    (means : n → E × Option V) :
    Matrix m n (MvPolynomial (Parameter E V) ℤ) :=
  (parameterMatrix S).submatrix rows (meanColumn ∘ means)

/-- A nonzero numeric block minor of the correct order proves independence
of the symbolic mean classes modulo the symbolic ideal column span. -/
theorem quotient_independence_of_block_minor
    (S : Supports E V) (rows : m ↪ Monomial V)
    (ideals : i → E × Monomial V) (means : n → E × Option V)
    (selectedRows : r ↪ m) (selectedCols : r ↪ i ⊕ n)
    (p b : ℕ) (point : Parameter E V → ℤ)
    (hideal : ((idealMatrix S rows ideals).map toRationalFunctions).rank ≤ b)
    (hsize : Fintype.card r = b + Fintype.card n)
    (hwitness : ((numericMatrix S p point).submatrix (rows ∘ selectedRows)
      (Sum.elim (idealColumn ∘ ideals) (meanColumn ∘ means) ∘ selectedCols)).det ≠ 0) :
    LinearIndependent (RationalFunctions (Parameter E V)) (fun j =>
      (LinearMap.range ((idealMatrix S rows ideals).map toRationalFunctions).mulVecLin).mkQ
        (((meanMatrix S rows means).map toRationalFunctions).col j)) := by
  apply linearIndependent_columns_of_injective
  apply (quotientMeans_injective_of_specialized_minor
    (idealMatrix S rows ideals) (meanMatrix S rows means) b selectedRows selectedCols
    p point hideal hsize ?_).1
  have hmatrix : joint (idealMatrix S rows ideals) (meanMatrix S rows means) =
      (parameterMatrix S).submatrix rows
        (Sum.elim (idealColumn ∘ ideals) (meanColumn ∘ means)) := by
    ext a (j | j) <;> rfl
  rw [hmatrix]
  change (((parameterMatrix S).submatrix (rows ∘ selectedRows)
    (Sum.elim (idealColumn ∘ ideals) (meanColumn ∘ means) ∘ selectedCols)).map
      (specialize p point)).det ≠ 0
  rwa [specialize_selected]

end QuarticBridge
