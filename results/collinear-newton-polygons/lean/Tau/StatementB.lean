import Tau.Statement

/-!
# Theorem B (linear bound): statement

Same objects as `Tau.Statement`: a sum of two products of `m` collinear
bivariate Laurent polynomials over a field. The bound is linear in `m`; the
order is optimal (a product of `m` binomials in pairwise non-parallel
directions is a zonotope with `2m` vertices).
-/

namespace TauNewton

variable {K : Type*} [Field K]

/-- **Claim B.** At most `60m + 2` vertices. -/
def ClaimB : Prop :=
  ∀ (m : ℕ) (f g : Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ j, IsCollinear (f j)) → (∀ j, IsCollinear (g j)) →
    numVertices (∏ j, f j + ∏ j, g j) ≤ 60 * m + 2

end TauNewton
