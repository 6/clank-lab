import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Definitions: chip-firing on a finite graph, divisorial gonality, and grid graphs. -/

open Finset
open scoped Classical

namespace GridGonality

/-- The graph Laplacian: `(lap G f) u = ∑_{w ~ u} (f u - f w)`. -/
noncomputable def lap {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℤ) (u : V) : ℤ :=
  ∑ w, if G.Adj u w then f u - f w else 0

/-- Linear equivalence of divisors. -/
def LinEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) (D E : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v, E v = D v - lap G f v

/-- `D` has positive rank: for every vertex `q` it is equivalent to an effective divisor
with a chip on `q`. -/
def PosRank {V : Type*} [Fintype V] (G : SimpleGraph V) (D : V → ℤ) : Prop :=
  ∀ q, ∃ E : V → ℤ, LinEquiv G D E ∧ (∀ v, 0 ≤ E v) ∧ 1 ≤ E q

/-- Divisorial gonality: the least degree of a divisor of positive rank. -/
noncomputable def gonality {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : V → ℤ, PosRank G D ∧ ∑ v, D v = k}

/-- The grid with side lengths `m`: points agree in all coordinates but one, where they
differ by one. -/
def grid {d : ℕ} (m : Fin d → ℕ) : SimpleGraph (∀ i, Fin (m i)) where
  Adj x y := ∃ i, (∀ j, j ≠ i → x j = y j) ∧
    ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)
  symm := ⟨fun x y ⟨i, h, h'⟩ => ⟨i, fun j hj => (h j hj).symm, h'.symm⟩⟩
  loopless := ⟨fun x ⟨i, _, h⟩ => by omega⟩

/-- Number of edges leaving `S`, counted as ordered pairs (inside, outside). -/
noncomputable def bd {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((univ : Finset (V × V)).filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-- Number of neighbors of `v` in `U`. -/
noncomputable def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (U.filter fun w => G.Adj v w).card

/-- `U` is closed for the chips `c`: a vertex outside `U` has at most as many neighbors in `U`
as it has chips, so Dhar's fire inside `U` burns no vertex outside `U`. -/
def Closed {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (U : Finset V) : Prop :=
  ∀ v, v ∉ U → degIn G U v ≤ c v

/-- The burning closure of `q`: the least closed set containing `q`
(`burnt_closed`, `mem_burnt` and `burnt_subset` in `Lower.lean`). -/
noncomputable def burnt {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (q : V) :
    Finset V :=
  univ.filter fun v => ∀ U : Finset V, q ∈ U → Closed G c U → v ∈ U

end GridGonality
