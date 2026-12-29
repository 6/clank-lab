import RuleRDefs

/-!
# Rule R+D and the star: definitions

Definitions only. The plain game is that of `PlainGame.lean`, threats and degrees are those of
`SmallHeavyDefs.lean`, the rows `Q(x, o)` and `freeAfter` those of `RuleRDefs.lean`.
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run
open scoped Classical

variable {V : Type*}

/-! ### Rule R+D -/

/-- The tests: a row `Q(x, o)` for each `x : V`, `o : Option V`, and a rectangle for all sets `A`, `B`. -/
abbrev Test (V : Type*) := (V × Option V) ⊕ (Finset V × Finset V)

/-- The pair `xy` lies in the test, when `F` are the free pairs. For a row this is `RuleR.Touches`. -/
def Has (F : SimpleGraph V) : Test V → V → V → Prop
  | .inl r, x, y => RuleR.Touches F x y r.1 r.2
  | .inr R, x, y => (x ∈ R.1 ∧ y ∈ R.2) ∨ (y ∈ R.1 ∧ x ∈ R.2)

/-- The bias `q`, the slack `e` (about `η q`), the share `th` of direct claims (`θ`), the exponents `l₁` of
the rows and `l₂` of the rectangles. -/
structure Params where
  q : ℕ
  e : ℕ
  th : ℝ
  l₁ : ℝ
  l₂ : ℝ

/-- A graph of free pairs with a queue for each test. -/
structure Board (V : Type*) where
  free : SimpleGraph V
  queue : Test V → ℕ

/-- A position with queues. -/
structure State (V : Type*) extends Pos V where
  queue : Test V → ℕ

/-- The exponent of a test. -/
def rate (p : Params) : Test V → ℝ := Sum.elim (fun _ => p.l₁) fun _ => p.l₂

/-- Breaker claims `xy`: the queues of the tests that contain it fall by `1`, but not below `0`. -/
noncomputable def claim (B : Board V) (x y : V) : Board V where
  free := B.free.deleteEdges {s(x, y)}
  queue := fun τ => B.queue τ - if Has B.free τ x y then 1 else 0

/-- Up to `m` direct claims at `x`, `k` of them made: each on the free partner `y` of `x` with the largest
`T(x, y)` at that time. They stop early only if `x` has no free partner. `M` is Maker's graph. -/
inductive Direct [Fintype V] (M : SimpleGraph V) (x : V) : ℕ → ℕ → Board V → Board V → Prop
  | done (B : Board V) : Direct M x 0 0 B B
  | stop (m : ℕ) (B : Board V) (h : ∀ y, ¬ B.free.Adj x y) : Direct M x m 0 B B
  | step {m k : ℕ} {B B' : Board V} (y : V) (free : B.free.Adj x y)
      (largest : ∀ y', B.free.Adj x y' → numThreats ⟨M, B.free⟩ x y' ≤ numThreats ⟨M, B.free⟩ x y)
      (rest : Direct M x m k (claim B x y) B') : Direct M x (m + 1) (k + 1) B B'

variable [Fintype V]

/-- The weight of a test at the start: `1` for a row, `4^(-n)` for a rectangle. -/
noncomputable def start : Test V → ℝ := Sum.elim (fun _ => 1) fun _ => (4 ^ Fintype.card V : ℝ)⁻¹

/-- The potential. -/
noncomputable def phi (p : Params) (Q : Test V → ℕ) : ℝ := ∑ τ, start τ * Real.exp (rate p τ * Q τ)

/-- `val(xy)`: how much a claim on `xy` lowers the potential. So it is the sum of
`start · (1 - e^(-l)) · e^(l Q)` over the tests that contain `xy` and have `Q ≥ 1`. -/
noncomputable def val (p : Params) (B : Board V) (x y : V) : ℝ :=
  phi p B.queue - phi p (claim B x y).queue

/-- `c` claims one by one, each on a free pair of largest `val` on the whole board. If no pair is free,
the rest is skipped. -/
inductive Greedy (p : Params) : ℕ → Board V → Board V → Prop
  | done (B : Board V) : Greedy p 0 B B
  | skip (c : ℕ) (B : Board V) (h : ∀ x y, ¬ B.free.Adj x y) : Greedy p c B B
  | step {c : ℕ} {B B' : Board V} (x y : V) (free : B.free.Adj x y)
      (largest : ∀ x' y', B.free.Adj x' y' → val p B x' y' ≤ val p B x y)
      (rest : Greedy p c (claim B x y) B') : Greedy p (c + 1) B B'

/-- `c`, the claims left after the threats. -/
noncomputable def left (p : Params) (P : Pos V) (u v : V) : ℕ := p.q - numThreats P u v

/-- The number of direct claims at each end. -/
noncomputable def direct (p : Params) (c : ℕ) : ℕ := ⌊p.th * c / 2⌋₊

/-- The queues of the tests that contain Maker's pair rise by `c - e` (by `0` if `c < e`). -/
noncomputable def raised (p : Params) (S : State V) (u v : V) : Test V → ℕ := fun τ =>
  S.queue τ + if Has S.free τ u v then left p S.toPos u v - p.e else 0

/-- One turn after Maker's pair `uv`: all threats are closed, then come the direct claims at `u`, those at
`v`, and the claims of largest `val`, `c` in all. -/
structure Turn (p : Params) (S S' : State V) (u v : V) : Prop where
  free_uv : S.free.Adj u v
  maker_eq : S'.maker = S.maker ⊔ SimpleGraph.edge u v
  enough : numThreats S.toPos u v ≤ p.q
  claims : ∃ k₁ k₂ B₁ B₂,
    Direct S'.maker u (direct p (left p S.toPos u v)) k₁
      ⟨RuleR.freeAfter S.toPos u v, raised p S u v⟩ B₁ ∧
    Direct S'.maker v (direct p (left p S.toPos u v)) k₂ B₁ B₂ ∧
    Greedy p (left p S.toPos u v - k₁ - k₂) B₂ ⟨S'.free, S'.queue⟩

/-- `N` turns from the empty board. In turn `t`, counted from `0`, Maker plays `u t`, `v t`. -/
structure Run (p : Params) (N : ℕ) (S : ℕ → State V) (u v : ℕ → V) : Prop where
  start : S 0 = ⟨⟨⊥, ⊤⟩, fun _ => 0⟩
  turn : ∀ t < N, Turn p (S t) (S (t + 1)) (u t) (v t)

/-! ### The rule as a strategy of the plain game -/

/-- A state after Maker's pair `m`: Breaker has claimed `q` free pairs (all, if there are fewer), and if `m`
was free and makes at most `q` threats, he has played a turn of rule R+D. -/
structure Next (p : Params) (S : State V) (m : V × V) (S' : State V) : Prop where
  maker_eq : S'.maker = (take S.toPos m).maker
  free_le : S'.free ≤ (take S.toPos m).free
  budget : (freePairs S'.toPos).card = (freePairs (take S.toPos m)).card - p.q
  rule : S.free.Adj m.1 m.2 → numThreats S.toPos m.1 m.2 ≤ p.q → Turn p S S' m.1 m.2

/-- The state after Maker's pairs in the list (latest first). -/
noncomputable def track (p : Params) : List (V × V) → State V
  | [] => ⟨⟨⊥, ⊤⟩, fun _ => 0⟩
  | m :: h => if H : ∃ S', Next p (track p h) m S' then H.choose else track p h

/-- Breaker's strategy: the pairs claimed on the way from `track p h` to `track p (m :: h)`. -/
noncomputable def rule (p : Params) : Strategy V
  | [] => ∅
  | m :: h => freePairs (take (track p h).toPos m) \ freePairs (track p (m :: h)).toPos

/-! ### The star, in a position `P` of the plain game with centre `x` -/

/-- `W`: the free partners `w` of `x` with `T(x, w) ≥ L`. -/
noncomputable def partners (P : Pos V) (x : V) (L : ℝ) : Finset V :=
  univ.filter fun w => P.free.Adj x w ∧ L ≤ numThreats P x w

/-- `δ_w` in edges: the leaves of `w` outside `F(x)`. -/
noncomputable def outer (P : Pos V) (x w : V) : ℕ :=
  (univ.filter fun y => P.maker.Adj w y ∧ ¬ P.free.Adj x y).card

/-- What a turn `zy` adds to `B_z`, in edges. `P` is the position before the turn, `F` are the free pairs
at the time `s` of the star with centre `x`. If `y ∈ F_s(x)` it is `q - d(z)`; otherwise it is the number of
threats at `z` that close a pair of `z` with `F_s(x)`. -/
noncomputable def cost (q : ℕ) (F : SimpleGraph V) (x z : V) (P : Pos V) (y : V) : ℝ :=
  if F.Adj x y then (q : ℝ) - deg P z else ((threats P z y).filter fun v => F.Adj x v).card

/-- `B_z` in edges, from Maker's pairs so far (latest first): the sum of `cost` over the turns at `z`. -/
noncomputable def spent (σ : Strategy V) (q : ℕ) (F : SimpleGraph V) (x z : V) : List (V × V) → ℝ
  | [] => 0
  | m :: h => spent σ q F x z h +
      if z = m.1 then cost q F x z (after σ h) m.2 else
        if z = m.2 then cost q F x z (after σ h) m.1 else 0

/-- **No exceptional star now.** For each centre `x` let `W` be the free partners with `T(x, w) ≥ L`. If
`|W| ≥ K`, then all but a share `κ` of the edges `wz` with `w ∈ W`, `z ∈ F(x)` have `B_z ≤ B`, and all but a
share `κ` of the `w ∈ W` have `δ_w ≤ D`. -/
def Tame (σ : Strategy V) (q : ℕ) (L K κ B D : ℝ) (h : List (V × V)) : Prop :=
  ∀ x, K ≤ (partners (after σ h) x L).card →
    (((partners (after σ h) x L ×ˢ univ).filter fun e => (after σ h).maker.Adj e.1 e.2 ∧
        (after σ h).free.Adj x e.2 ∧ B < spent σ q (after σ h).free x e.2 h).card : ℝ) ≤
      κ * ((partners (after σ h) x L ×ˢ univ).filter fun e => (after σ h).maker.Adj e.1 e.2 ∧
        (after σ h).free.Adj x e.2).card ∧
    (((partners (after σ h) x L).filter fun w => D < outer (after σ h) x w).card : ℝ) ≤
      κ * (partners (after σ h) x L).card

end StarTwins
