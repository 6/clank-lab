import HeavySlackDefs
import PlainGame

/-!
# Rule R: definitions

Definitions only. The plain game, threats and degrees are those of `SmallHeavyDefs.lean`; `afterThreats`
(the free pairs after Maker's pair and the closed threats) is that of `HeavySlackDefs.lean`.

A row is an `o : Option V`: `some w` stands for `F(w)`, the free partners of `w`, and `none` for all
vertices (`∗` in the note). `queue x o` is the queue `Q(x, o)`, a natural number.
-/

namespace RuleR

open Finset
open SmallHeavy hiding Params State Turn Run
open scoped Classical

/-- The bias `q`, the slack `e` (about `η q`), the exponent `l` (`κ` in the note). -/
structure Params where
  q : ℕ
  e : ℕ
  l : ℝ

/-- A graph of free pairs with queues. -/
structure Board (V : Type*) where
  free : SimpleGraph V
  queue : V → Option V → ℕ

/-- A position with queues. -/
structure State (V : Type*) extends Pos V where
  queue : V → Option V → ℕ

variable {V : Type*}

/-- `z` lies in the row `o`: every vertex lies in `none`, and the free partners of `w` lie in `some w`. -/
def InRow (F : SimpleGraph V) : Option V → V → Prop
  | none, _ => True
  | some w, z => F.Adj w z

/-- The queues that a pair `xy` touches: `Q(x, o)` for the rows `o` of `y`, and `Q(y, o)` for the rows of
`x`. -/
def Touches (F : SimpleGraph V) (x y : V) (a : V) (o : Option V) : Prop :=
  (a = x ∧ InRow F o y) ∨ (a = y ∧ InRow F o x)

/-- The weight of a queue: `e^{l Q}` if `Q ≥ 1`, else `0`. -/
noncomputable def wt (l : ℝ) (k : ℕ) : ℝ := if 1 ≤ k then Real.exp (l * k) else 0

/-- `val(xy)`: the total weight of the queues that a claim on `xy` lowers. -/
noncomputable def val [Fintype V] (l : ℝ) (B : Board V) (x y : V) : ℝ :=
  (∑ o, if InRow B.free o y then wt l (B.queue x o) else 0) +
    ∑ o, if InRow B.free o x then wt l (B.queue y o) else 0

/-- Breaker claims `xy`: the queues that `xy` touches fall by `1`, but not below `0`. -/
noncomputable def claim (B : Board V) (x y : V) : Board V where
  free := B.free.deleteEdges {s(x, y)}
  queue := fun a o => B.queue a o - if Touches B.free x y a o then 1 else 0

/-- `c` claims one by one, each on a free pair of largest `val` on the whole board. If no pair is free,
the rest is skipped. -/
inductive Greedy [Fintype V] (l : ℝ) : ℕ → Board V → Board V → Prop
  | done (B : Board V) : Greedy l 0 B B
  | skip (c : ℕ) (B : Board V) (h : ∀ x y, ¬ B.free.Adj x y) : Greedy l c B B
  | step {c : ℕ} {B B' : Board V} (x y : V) (free : B.free.Adj x y)
      (largest : ∀ x' y', B.free.Adj x' y' → val l B x' y' ≤ val l B x y)
      (rest : Greedy l c (claim B x y) B') : Greedy l (c + 1) B B'

/-- The free pairs after Maker took `uv` and Breaker closed all threats. -/
def freeAfter (P : Pos V) (u v : V) : SimpleGraph V := HeavySlack.afterThreats ⟨P, fun _ => 0⟩ u v

variable [Fintype V]

/-- `c`, the claims left after the threats. -/
noncomputable def left (p : Params) (P : Pos V) (u v : V) : ℕ := p.q - numThreats P u v

/-- The queues that Maker's pair touches rise by `c - e` (by `0` if `c < e`). The rows are those before
the turn. -/
noncomputable def raised (p : Params) (S : State V) (u v : V) : V → Option V → ℕ := fun a o =>
  S.queue a o + if Touches S.free u v a o then left p S.toPos u v - p.e else 0

/-- One turn after Maker's pair `uv`: all threats are closed, then the claims left follow rule R. -/
structure Turn (p : Params) (S S' : State V) (u v : V) : Prop where
  free_uv : S.free.Adj u v
  maker_eq : S'.maker = S.maker ⊔ SimpleGraph.edge u v
  enough : numThreats S.toPos u v ≤ p.q
  claims : Greedy p.l (left p S.toPos u v) ⟨freeAfter S.toPos u v, raised p S u v⟩ ⟨S'.free, S'.queue⟩

/-- `N` turns from the empty board. In turn `t`, counted from `0`, Maker plays `u t`, `v t`. -/
structure Run (p : Params) (N : ℕ) (S : ℕ → State V) (u v : ℕ → V) : Prop where
  start : S 0 = ⟨⟨⊥, ⊤⟩, fun _ _ => 0⟩
  turn : ∀ t < N, Turn p (S t) (S (t + 1)) (u t) (v t)

/-! ### Accounts for a pair

Fix a pair `xy`. A turn in which Maker plays `xz` counts for `xy` if `z` is a free partner of `y` before
the turn, and the same with `x` and `y` exchanged. Only such turns raise `T(x, y)`, by `1` each. -/

/-- The other end of the pair `uv`. -/
noncomputable def oth (u v x : V) : V := if x = u then v else u

/-- Maker plays the pair `uv` at `x`, with a free partner of `y`. -/
def Counts (S : State V) (u v x y : V) : Prop := (x = u ∨ x = v) ∧ S.free.Adj y (oth u v x)

/-- The sum of `f` over the turns `s < t` that count for the pair `xy`. Here `f S u v x y` is what a turn
at `x` contributes when Maker plays `uv` from the state `S`. -/
noncomputable def pairSum (S : ℕ → State V) (u v : ℕ → V) (f : State V → V → V → V → V → ℝ) (t : ℕ)
    (x y : V) : ℝ :=
  ∑ s ∈ range t, ((if Counts (S s) (u s) (v s) x y then f (S s) (u s) (v s) x y else 0) +
    if Counts (S s) (u s) (v s) y x then f (S s) (u s) (v s) y x else 0)

/-- The common free partners of `x` and `y`. -/
noncomputable def common (F : SimpleGraph V) (x y : V) : ℕ :=
  (univ.filter fun z => F.Adj x z ∧ F.Adj y z).card

/-- The threats closed at `x` inside `F(y)` when Maker plays `uv` at `x`. -/
noncomputable def tIn (S : State V) (u v x y : V) : ℕ :=
  ((threats S.toPos x (oth u v x)).filter fun w => S.free.Adj y w).card

/-- The burned vertices: the threats closed at `x` outside `F(y)` when Maker plays `uv` at `x`. -/
noncomputable def tOut (S : State V) (u v x y : V) : ℕ :=
  ((threats S.toPos x (oth u v x)).filter fun w => ¬ S.free.Adj y w).card

/-- The excess of a turn at `x` for the pair `xy`, in edges: how far `c + tIn` stays below `h q`, where
`(h q)² = q² - 2 n + 2 |F(x) ∩ F(y)|`. (The note divides by `q` and has `β n` for `q²`.) -/
noncomputable def excess (q : ℕ) (S : State V) (u v x y : V) : ℝ :=
  max 0 (√((q : ℝ) ^ 2 - 2 * Fintype.card V + 2 * common S.free x y) -
    ((q - numThreats S.toPos u v : ℕ) + tIn S u v x y))

/-- In the plain game against the strategy `σ`, each of Maker's pairs had an end of degree below `d` when he
took it. -/
def LightEnd (σ : PlainGame.Strategy V) (d : ℝ) : List (V × V) → Prop
  | [] => True
  | m :: h => ((deg (PlainGame.after σ h) m.1 : ℝ) < d ∨ (deg (PlainGame.after σ h) m.2 : ℝ) < d) ∧
      LightEnd σ d h

end RuleR
