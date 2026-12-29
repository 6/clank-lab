import SmallHeavyDefs

/-!
# The plain game against a strategy of Breaker: definitions

Definitions only. Maker and Breaker share the pairs of a finite set `V`. In each turn Maker takes one
free pair, then Breaker claims `q` free pairs, or all of them if fewer than `q` are left. A position
(`SmallHeavy.Pos`) is Maker's graph with the graph of free pairs. `SmallHeavy.deg` is the degree in
Maker's graph.
-/

namespace PlainGame

open Finset SmallHeavy
open scoped Classical

variable {V : Type*}

/-- A strategy of Breaker: his claims as a function of Maker's pairs so far. The latest pair, the one he
answers, stands first. So he sees only the past. -/
abbrev Strategy (V : Type*) := List (V × V) → Finset (Sym2 V)

/-- Maker takes the pair `m`. -/
def take (P : Pos V) (m : V × V) : Pos V :=
  ⟨P.maker ⊔ SimpleGraph.edge m.1 m.2, P.free.deleteEdges {s(m.1, m.2)}⟩

/-- Breaker claims the pairs in `C`. -/
def claim (P : Pos V) (C : Finset (Sym2 V)) : Pos V := ⟨P.maker, P.free.deleteEdges C⟩

/-- The position after Maker took the pairs in the list (latest first) and Breaker answered each. -/
def after (σ : Strategy V) : List (V × V) → Pos V
  | [] => ⟨⊥, ⊤⟩
  | m :: h => claim (take (after σ h) m) (σ (m :: h))

/-- Each of Maker's pairs was free when he took it. -/
def Legal (σ : Strategy V) : List (V × V) → Prop
  | [] => True
  | m :: h => (after σ h).free.Adj m.1 m.2 ∧ Legal σ h

/-- The free pairs of a position. -/
noncomputable def freePairs [Fintype V] (P : Pos V) : Finset (Sym2 V) :=
  univ.filter fun e => e ∈ P.free.edgeSet

/-- The strategy keeps the rules of the game with bias `q`: Breaker claims only pairs that are free after
Maker's move, and exactly `q` of them, or all if fewer than `q` are free. -/
def Obeys [Fintype V] (q : ℕ) (σ : Strategy V) : Prop :=
  ∀ m h, σ (m :: h) ⊆ freePairs (take (after σ h) m) ∧
    (σ (m :: h)).card = min q (freePairs (take (after σ h) m)).card

end PlainGame
