import Mathlib

/-!
# The theorem, stated from Mathlib's definitions

This file imports only Mathlib. It states the main theorem of the paper as the
proposition `Challenge.TheoremW`; `Checks.lean` proves it from the development
in `Tau/` and `TauW/` and checks its axioms.

A bivariate Laurent polynomial over a field `K` is an element of Mathlib's
`AddMonoidAlgebra K (ℤ × ℤ)`: a finitely supported function `ℤ × ℤ → K`
(its coefficients, `F.coeff`) with the convolution product. Its support
`F.coeff.support` is the finite set of exponents with nonzero coefficient.
-/

namespace Challenge

/-- A point `p` of a finite set `S ⊆ ℤ²` is a vertex if some integer linear
functional takes its strictly smallest value on `S` at `p`. For finite `S`
these are exactly the vertices of the convex hull of `S` (paper, Lemma 2.1). -/
def IsVertex (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  p ∈ S ∧ ∃ w : ℤ × ℤ, ∀ q ∈ S, q ≠ p → w.1 * p.1 + w.2 * p.2 < w.1 * q.1 + w.2 * q.2

open Classical in
/-- The number of vertices of the Newton polygon of `F`. -/
noncomputable def numVertices {K : Type} [Field K] (F : AddMonoidAlgebra K (ℤ × ℤ)) : ℕ :=
  (F.coeff.support.filter (IsVertex F.coeff.support)).card

/-- The support of `f` lies on one affine line `a + ℤ d` (`0` and monomials included). -/
def IsCollinear {K : Type} [Field K] (f : AddMonoidAlgebra K (ℤ × ℤ)) : Prop :=
  ∃ a d : ℤ × ℤ, ∀ p ∈ f.coeff.support, ∃ k : ℤ, p = a + k • d

/-- The main theorem: one function `V` of `k` and `m` bounds, over every field,
the number of vertices of the Newton polygon of a sum of `k` products of `m`
collinear Laurent polynomials. `V` is chosen before the field, the degrees, the
numbers of terms and the coefficients. -/
def TheoremW : Prop :=
  ∃ V : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] (k m : ℕ)
    (f : Fin k → Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ i j, IsCollinear (f i j)) → numVertices (∑ i, ∏ j, f i j) ≤ V k m

end Challenge
