import TestRuleMain

/-!
# Section 3, the star: definitions

A run of the rule with `N` turns; `N` is the time `s` of the dangerous star. Everything is counted in vertices, joins
and claims; the division by `q` and `q²` comes later.
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg)
open StarTwins (rect starAt nbr)
open TestRule
open scoped Classical

variable {V S : Type*}

/-- The turns before `t` in which `w` gets a new neighbour. -/
noncomputable def joins (u v : ℕ → V) (t : ℕ) (w : V) : Finset ℕ := (range t).filter fun j => w = u j ∨ w = v j

/-- The new neighbour `z` of `w` in turn `t`. -/
noncomputable def leaf (u v : ℕ → V) (w : V) (t : ℕ) : V := RuleR.oth (u t) (v t) w

variable [Fintype V]

/-- The new vertices of the join of `w` in turn `t`: `N(z) ∩ F(w)` just before it. -/
noncomputable def news (St : ℕ → State V S) (u v : ℕ → V) (w : V) (t : ℕ) : Finset V :=
  threats (St t).toPos w (leaf u v w t)

/-- `N(w) ∩ F(z)` just before the join: `x`. -/
noncomputable def seen (St : ℕ → State V S) (u v : ℕ → V) (w : V) (t : ℕ) : Finset V :=
  threats (St t).toPos (leaf u v w t) w

variable [Fintype S]

/-- **What section 2 gives for the run:** enough claims in each turn, (Row) and (Rect) and (Sparse), with the errors
`ε₁ q²` for a row and `B₀` for a rectangle. Here `a q² = q² - 2n`. -/
structure Frame (q : ℕ) (η ε₁ B₀ c₀ a : ℝ) (N : ℕ) (St : ℕ → State V S) (u v : ℕ → V) : Prop where
  many : ∀ t < N, c₀ * q ≤ cl q St u v t
  deg_le : ∀ t ≤ N, ∀ x, deg (St t).toPos x ≤ q
  free_le : ∀ t ≤ N, ∀ x, ((nbr (St t).free x).card : ℝ) ≤
    (((q : ℝ) - deg (St t).toPos x) ^ 2 - a * (q : ℝ) ^ 2) / 2 + ε₁ * (q : ℝ) ^ 2
  rect : ∀ A B : Finset V, Pays q η B₀ St u v (rect A B) 0 N
  sparse : ∀ A B : Finset V, (((A ×ˢ B).filter fun e => (St N).maker.Adj e.1 e.2).card : ℝ) ≤
    2 * (A.card * B.card + 2 * B₀) / (c₀ * q)

/-- `w` breaks (L2) for the set `B` by more than `k` vertices: claims with the factor `1 - η` for the leaves in `B`, and
all new vertices of `w` in `B`. -/
def Breaks (q : ℕ) (η k : ℝ) (N : ℕ) (St : ℕ → State V S) (u v : ℕ → V) (B : Finset V) (w : V) : Prop :=
  B.card + k < (1 - η) * ∑ t ∈ (joins u v N w).filter (fun t => leaf u v w t ∈ B), (cl q St u v t : ℝ) +
    ∑ t ∈ joins u v N w, ((news St u v w t ∩ B).card : ℝ)

/-- `w` has more than `2|X|/(c₀q) + k` neighbours in `X`. -/
def Crowds (q : ℕ) (c₀ k : ℝ) (N : ℕ) (St : ℕ → State V S) (X : Finset V) (w : V) : Prop :=
  2 * X.card / (c₀ * q) + k < ((nbr (St N).maker w ∩ X).card : ℝ)

end StarGame
