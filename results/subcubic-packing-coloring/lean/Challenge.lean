import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Statement of the theorem and of the one cited input

`SubcubicPacking.packing_coloring`, in `SubcubicPacking/Main.lean`, proves `MainStatement` from the hypothesis
`KostochkaYanceyStatement`. Graphs, connectivity, degrees, distances and chromatic numbers are Mathlib's.
-/

namespace SubcubicPacking

/-- The Petersen graph: the two-element subsets of a five-element set, adjacent when disjoint. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} where
  Adj a b := Disjoint a.1 b.1
  symm := ⟨fun _ _ h => Disjoint.symm h⟩
  loopless := ⟨fun a h => by
    have := a.2
    rw [disjoint_self.mp h] at this
    simp at this⟩

/-- `c` is an `(a 0, …, a (k-1))`-packing coloring of `G`: any two vertices of color `i` are at distance
greater than `a i`. -/
def IsPackingColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (a : Fin k → ℕ) (c : V → Fin k) : Prop :=
  ∀ u v, u ≠ v → c u = c v → (a (c u) : ℕ∞) < G.edist u v

/-- The main theorem: a finite connected graph of maximum degree at most three has a
`(1,2,2,2,2,2)`-packing coloring, unless it is the Petersen graph. -/
def MainStatement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.maxDegree ≤ 3 → ¬ Nonempty (G ≃g petersen) →
      ∃ c : V → Fin 6, IsPackingColoring G ![1,2,2,2,2,2] c

/-! ### The cited theorem of Kostochka and Yancey -/

/-- `G` has chromatic number `k`, and every proper subgraph of `G` is `(k - 1)`-colorable. -/
def IsCritical (k : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  G.chromaticNumber = k ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

/-- The DHGO-composition: delete the edge `xy` of `L`, split the vertex `z` of `R` into two vertices, one
keeping the neighbors in `S` and one the other neighbors, and identify them with `x` and `y`. -/
def dhgo {V W : Type} (L : SimpleGraph V) (R : SimpleGraph W) (x y : V) (z : W) (S : Set W) :
    SimpleGraph (V ⊕ {w : W // w ≠ z}) where
  Adj
    | .inl a, .inl b => L.Adj a b ∧ s(a,b) ≠ s(x,y)
    | .inr a, .inr b => R.Adj a b
    | .inl a, .inr b | .inr b, .inl a => R.Adj z b ∧ (a = x ∧ b.1 ∈ S ∨ a = y ∧ b.1 ∉ S)
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact R.adj_symm h⟩
  loopless := ⟨by
    rintro (a|a) h
    · exact h.1.ne rfl
    · exact R.irrefl h⟩

/-- The `k`-Ore graphs: those obtained from copies of the complete graph on `k` vertices by
DHGO-compositions, where both parts of the split vertex have a neighbor. -/
inductive IsOre (k : ℕ) : {V : Type} → SimpleGraph V → Prop
  | complete : IsOre k (⊤ : SimpleGraph (Fin k))
  | iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} : G ≃g H → IsOre k G → IsOre k H
  | compose {V W : Type} {L : SimpleGraph V} {R : SimpleGraph W} {x y : V} {z : W} {S : Set W} :
      IsOre k L → IsOre k R → L.Adj x y → (∃ w ∈ S, R.Adj z w) → (∃ w ∉ S, R.Adj z w) →
      IsOre k (dhgo L R x y z S)

/-- A. Kostochka and M. Yancey, *A Brooks-type result for sparse critical graphs*, Combinatorica 38 (2018),
887–934, Theorem 6, second sentence: if `k ≥ 4` and the finite graph `G` is `k`-critical and not a `k`-Ore
graph, then `|E(G)| ≥ ((k+1)(k-2)|V(G)| - y) / (2(k-1))`, where `y = max {2k-6, k^2-5k+2}`. -/
def KostochkaYanceyStatement : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsCritical k G → ¬ IsOre k G →
    (((k:ℚ) + 1) * (k - 2) * Nat.card V - max (2 * (k:ℚ) - 6) ((k:ℚ) ^ 2 - 5 * k + 2)) / (2 * ((k:ℚ) - 1)) ≤
      Nat.card G.edgeSet

end SubcubicPacking
