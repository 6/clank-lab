import Mathlib

/-!
# The three theorems, stated from Mathlib's definitions

This file imports only Mathlib. It states Theorems A, B and C of the paper as
propositions; `Checks.lean` proves them from the development in `Tau/` and
`TauExt/` and checks their axioms.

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

/-- The support of `f` lies on one line parallel to `d`. -/
def IsParallelTo {K : Type} [Field K] (f : AddMonoidAlgebra K (ℤ × ℤ)) (d : ℤ × ℤ) : Prop :=
  ∃ a : ℤ × ℤ, ∀ p ∈ f.coeff.support, ∃ n : ℤ, p = a + n • d

/-- Theorem A: `f₁⋯fₘ + g₁⋯gₘ` with collinear factors has at most `8m² + 8m + 2` vertices. -/
def TheoremA : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (f g : Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ j, IsCollinear (f j)) → (∀ j, IsCollinear (g j)) →
    numVertices (∏ j, f j + ∏ j, g j) ≤ 8 * m ^ 2 + 8 * m + 2

/-- Theorem B: the same polynomials have at most `60m + 2` vertices. -/
def TheoremB : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (f g : Fin m → AddMonoidAlgebra K (ℤ × ℤ)),
    (∀ j, IsCollinear (f j)) → (∀ j, IsCollinear (g j)) →
    numVertices (∏ j, f j + ∏ j, g j) ≤ 60 * m + 2

/-- Theorem C: for linearly independent `u, v`, a sum of `k` products of factors
each supported on a line parallel to `u` or to `v` has at most `4k` vertices. -/
def TheoremC : Prop :=
  ∀ (K : Type) [Field K] (u v : ℤ × ℤ), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ (k : ℕ) (m : Fin k → ℕ) (f : (i : Fin k) → Fin (m i) → AddMonoidAlgebra K (ℤ × ℤ)),
      (∀ i j, IsParallelTo (f i j) u ∨ IsParallelTo (f i j) v) →
      numVertices (∑ i, ∏ j, f i j) ≤ 4 * k

end Challenge
