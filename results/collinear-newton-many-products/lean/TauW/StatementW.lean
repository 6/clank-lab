import Tau.Statement

/-!
# Theorem W (statement): degree-free bound for sums of products of collinear factors

Reuses `TauNewton.IsCollinear` and `TauNewton.numVertices` from the frozen
Theorem A statement. There is a single function `V` of `k` and `m` such that,
over every field, the Newton polygon of a sum of `k` products of `m` collinear
Laurent polynomials has at most `V k m` vertices. The bound does not depend on
the field, the degrees, the numbers of terms or the coefficients. Products
with fewer factors are covered by padding with the monomial `1`.
-/

namespace TauNewton

/-- **Claim W.** -/
def ClaimW : Prop :=
  ∃ V : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] (k m : ℕ)
    (f : Fin k → Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ i j, IsCollinear (f i j)) → numVertices (∑ i, ∏ j, f i j) ≤ V k m

end TauNewton
