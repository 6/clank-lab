import SmallHeavyDefs

/-!
# The rule of Theorem HS1: definitions

Definitions only. The plain game (`Pos`, `PlainTurn`), the threats and the degrees are those of
`SmallHeavyDefs.lean`.

Two harmless changes against the note. Every vertex has a level from the start, `0` at first, and
the claims of an HH turn lower it also at a light end. In the weights a light end counts `0`, as in
the note. So a vertex may enter with a level below `0`, but never above `0`. And in an HL turn the
heavy partners may be claimed in any order.
-/

namespace HeavySlack

open Finset SmallHeavy
open scoped Classical

/-- The parameters: Breaker's claims `q`, the degree `D` from which on a vertex is heavy (`⌈δq⌉`), the
slack `e` (`⌊ηq⌋`), and the exponent `l` (`λ` in the note). -/
structure Params where
  q : ℕ
  D : ℕ
  e : ℕ
  l : ℝ

/-- A position with a level at each vertex. -/
structure State (V : Type*) extends Pos V where
  level : V → ℤ

/-- The free pairs and the levels during Breaker's claims. -/
structure Board (V : Type*) where
  free : SimpleGraph V
  level : V → ℤ

variable {V : Type*}

/-- The weight of a pair: `e^{l P}` summed over its heavy ends, where `H` says which are heavy. -/
noncomputable def weight (l : ℝ) (H : V → Prop) (B : Board V) (x y : V) : ℝ :=
  (if H x then Real.exp (l * B.level x) else 0) + if H y then Real.exp (l * B.level y) else 0

/-- Breaker claims `xy`: it is no longer free, and the levels of both ends fall by `1`. -/
noncomputable def Board.claim (B : Board V) (x y : V) : Board V where
  free := B.free.deleteEdges {s(x, y)}
  level := fun w => if w = x ∨ w = y then B.level w - 1 else B.level w

/-- `c` claims one by one, each on a free pair of largest weight. If there is no free pair with a
heavy end, the other claims are skipped. -/
inductive Greedy (l : ℝ) (H : V → Prop) : ℕ → Board V → Board V → Prop
  | done (B : Board V) : Greedy l H 0 B B
  | skip (c : ℕ) (B : Board V) (h : ∀ x y, B.free.Adj x y → ¬ H x) : Greedy l H c B B
  | step {c : ℕ} {B B' : Board V} (x y : V) (free : B.free.Adj x y) (heavy : H x)
      (largest : ∀ x' y', B.free.Adj x' y' → weight l H B x' y' ≤ weight l H B x y)
      (rest : Greedy l H c (B.claim x y) B') : Greedy l H (c + 1) B B'

/-- The free pairs after Maker took `uv` and Breaker closed all threats. -/
def afterThreats (S : State V) (u v : V) : SimpleGraph V where
  Adj x y := S.free.Adj x y ∧ ∀ a b, Ends u v a b →
    (x = a → y ≠ b ∧ ¬ S.maker.Adj b y) ∧ (y = a → x ≠ b ∧ ¬ S.maker.Adj b x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b e => ⟨(h.2 a b e).2, (h.2 a b e).1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [Fintype V]

/-- `v` is heavy: its degree has reached `D`. -/
def Heavy (p : Params) (S : State V) (v : V) : Prop := p.D ≤ deg S.toPos v

/-- The claims left after the threats. -/
noncomputable def left (p : Params) (S : State V) (u v : V) : ℕ := p.q - numThreats S.toPos u v

/-- One turn in which Breaker follows the rule, after Maker's pair `uv`. -/
structure Turn (p : Params) (S S' : State V) (u v : V) : Prop where
  free_uv : S.free.Adj u v
  maker_eq : S'.maker = S.maker ⊔ SimpleGraph.edge u v
  /-- There are enough claims for the threats. -/
  enough : numThreats S.toPos u v ≤ p.q
  /-- Both ends were heavy: their levels rise by `c - e`, then `c` greedy claims follow. -/
  hh : Heavy p S u → Heavy p S v → Greedy p.l (Heavy p S) (left p S u v)
    ⟨afterThreats S u v, fun w => if w = u ∨ w = v then S.level w + (left p S u v - p.e : ℤ)
      else S.level w⟩ ⟨S'.free, S'.level⟩
  /-- Only `b` was heavy: `b` closes its pairs to a set `C` of at most `c` partners, and to all of them
  if there are fewer than `c`. Heavy partners come first, and their levels fall by `1`. -/
  hl : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → ∃ C : Finset V,
    (∀ w ∈ C, (afterThreats S u v).Adj b w) ∧ C.card ≤ left p S u v ∧
    (C.card = left p S u v ∨ ∀ w, (afterThreats S u v).Adj b w → w ∈ C) ∧
    (∀ w ∈ C, ∀ w', (afterThreats S u v).Adj b w' → w' ∉ C → Heavy p S w' → Heavy p S w) ∧
    (∀ x y, S'.free.Adj x y ↔ (afterThreats S u v).Adj x y ∧ ¬ (x = b ∧ y ∈ C) ∧ ¬ (y = b ∧ x ∈ C)) ∧
    ∀ w, S'.level w = if w ∈ C ∧ Heavy p S w then S.level w - 1 else S.level w
  /-- Both ends were light: only the threats are closed. -/
  ll : ¬ Heavy p S u → ¬ Heavy p S v → S'.free = afterThreats S u v ∧ S'.level = S.level

/-- `N` turns from the empty board. In turn `t`, counted from `0`, Maker plays `u t`, `v t`. -/
structure Run (p : Params) (N : ℕ) (S : ℕ → State V) (u v : ℕ → V) : Prop where
  maker_start : (S 0).maker = ⊥
  free_start : (S 0).free = ⊤
  level_start : ∀ x, (S 0).level x = 0
  turn : ∀ t < N, Turn p (S t) (S (t + 1)) (u t) (v t)

end HeavySlack
