import Mathlib

/-!
# Newton polygons of sums of two products of collinear polynomials: statement

Bivariate Laurent polynomials over a field `K` are `AddMonoidAlgebra K (ℤ × ℤ)`.
A polynomial is *collinear* if its support lies on one affine line of `ℤ × ℤ`
(monomials included).  A point of a finite set `S ⊆ ℤ × ℤ` is a *vertex*
(of `conv S`) iff some integer linear functional is minimised on `S` at that
point only; for finite planar sets this is exactly the vertex set of the
convex hull (every vertex of a polygon is exposed, and a rational exposing
functional can be scaled to an integer one).
-/

namespace TauNewton

open AddMonoidAlgebra

variable {K : Type*} [Field K]

/-- The weight of an exponent under an integer linear functional. -/
def wt (w p : ℤ × ℤ) : ℤ := w.1 * p.1 + w.2 * p.2

/-- `p` is a vertex of the convex hull of the finite set `S`. -/
def IsVertex (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  p ∈ S ∧ ∃ w : ℤ × ℤ, ∀ q ∈ S, q ≠ p → wt w p < wt w q

/-- The support of `f` lies on one affine line. -/
def IsCollinear (f : AddMonoidAlgebra K (ℤ × ℤ)) : Prop :=
  ∃ a d : ℤ × ℤ, ∀ p ∈ f.coeff.support, ∃ k : ℤ, p = a + k • d

open Classical in
/-- The number of vertices of the Newton polygon of `F`. -/
noncomputable def numVertices (F : AddMonoidAlgebra K (ℤ × ℤ)) : ℕ :=
  (F.coeff.support.filter (IsVertex F.coeff.support)).card

/-- **Claim.** A sum of two products of `m` collinear Laurent polynomials has a
Newton polygon with at most `8m² + 8m + 2` vertices, whatever the degrees and
coefficients. -/
def Claim : Prop :=
  ∀ (m : ℕ) (f g : Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ j, IsCollinear (f j)) → (∀ j, IsCollinear (g j)) →
    numVertices (∏ j, f j + ∏ j, g j) ≤ 8 * m ^ 2 + 8 * m + 2

end TauNewton
