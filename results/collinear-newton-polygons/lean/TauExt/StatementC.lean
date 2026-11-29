import Tau.Statement

/-!
# Theorem C (statement): sums of products of factors on lines in two directions

Reuses `TauNewton.wt`, `TauNewton.IsVertex` and `TauNewton.numVertices` from the
frozen Theorem A statement.  A factor is *parallel to `d`* if its support lies on
one line `a + ℤ d` (monomials and `0` included).  For linearly independent
`u v : ℤ × ℤ`, a sum of `k` products of factors each parallel to `u` or to `v`
has a Newton polygon with at most `4k` vertices, whatever the numbers of factors,
their lengths, degrees and coefficients.
-/

namespace TauNewton

open AddMonoidAlgebra

variable {K : Type*} [Field K]

/-- The support of `f` lies on one line parallel to `d`. -/
def IsParallelTo (f : AddMonoidAlgebra K (ℤ × ℤ)) (d : ℤ × ℤ) : Prop :=
  ∃ a : ℤ × ℤ, ∀ p ∈ f.coeff.support, ∃ n : ℤ, p = a + n • d

/-- **Claim C.** -/
def ClaimC : Prop :=
  ∀ (u v : ℤ × ℤ), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ (k : ℕ) (m : Fin k → ℕ) (f : (i : Fin k) → Fin (m i) → AddMonoidAlgebra K (ℤ × ℤ)),
      (∀ i j, IsParallelTo (f i j) u ∨ IsParallelTo (f i j) v) →
      numVertices (∑ i, ∏ j, f i j) ≤ 4 * k

end TauNewton
