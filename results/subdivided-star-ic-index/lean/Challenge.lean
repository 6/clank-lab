import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Basic

/-!
# The IC-index of the once-subdivided star

The definitions below are those of the paper. The theorem proved in `Main.lean`
is `SubdividedStar.icIndex_eq : SubdividedStar.Statement`.
-/

namespace SubdividedStar

open Classical in
/-- An IC-coloring of a finite graph gives every vertex a positive integer such that
every integer from 1 to the sum of all labels is the sum of the labels on the vertices
of some connected subgraph. -/
def IsICColoring {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, 0 < f v) ∧
  ∀ k, 1 ≤ k → k ≤ ∑ v, f v → ∃ H : G.Subgraph, H.Connected ∧ ∑ v with v ∈ H.verts, f v = k

/-- The IC-index of `G` is `m`: the largest sum of all labels in an IC-coloring is `m`. -/
def HasICIndex {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  IsGreatest {s | ∃ f : V → ℕ, IsICColoring G f ∧ ∑ v, f v = s} m

/-- The graph `ST(n; 3ⁿ)`: `n` paths with three vertices, glued at one end vertex.
The common vertex is `none`. The other vertices of path `i` are `some (i, false)`, next to
the common vertex, and `some (i, true)`, the far end. -/
def star (n : ℕ) : SimpleGraph (Option (Fin n × Bool)) :=
  SimpleGraph.fromRel fun u v =>
    ∃ i, (u = none ∧ v = some (i, false)) ∨ (u = some (i, false) ∧ v = some (i, true))

/-- Conjecture 2.5 of Salehi, Lee and Khatirinejad. -/
def Statement : Prop := ∀ n, 4 ≤ n → HasICIndex (star n) (3 ^ n + 3)

end SubdividedStar
