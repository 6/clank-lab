import Mathlib

/-!
# Few heavy vertices: definitions

Definitions only; the proofs are in `SmallHeavy.lean`.

Two players share the pairs of a finite vertex set `V`. In each turn Maker takes one free pair, then
Breaker closes at most `q` free pairs. Maker wants a triangle. `Pos` and `PlainTurn` are this plain
game. `State`, `Turn` and `Run` add the book-keeping of the rule of section 2: Breaker answers all
threats and spends the claims that are left at the two ends of Maker's pair, heavy partners of high
level first.

The rule is a relation: it fixes how many claims each end gets and which partners come first, and
leaves ties, the rounding of `c / 2`, and extra closings open. So a theorem about every `Run` holds
for every way of filling these in, and for every Maker.
-/

namespace SmallHeavy

open Finset
open scoped Classical

variable {V : Type*}

/-! ### The plain game -/

/-- A position: Maker's graph and the graph of free pairs. Breaker's pairs are all the others. -/
structure Pos (V : Type*) where
  maker : SimpleGraph V
  free : SimpleGraph V

/-- The pairs that are free in `P`, no longer free in `P'`, and different from Maker's pair `uv`:
these are Breaker's claims in the turn. -/
noncomputable def breakerClaims [Fintype V] (P P' : Pos V) (u v : V) : Finset (Sym2 V) :=
  univ.filter fun e => e ∈ P.free.edgeSet ∧ e ∉ P'.free.edgeSet ∧ e ≠ s(u, v)

/-- One turn of the game: Maker takes the free pair `uv`, then Breaker closes at most `q` pairs. -/
structure PlainTurn [Fintype V] (q : ℕ) (P P' : Pos V) (u v : V) : Prop where
  free_uv : P.free.Adj u v
  maker_eq : P'.maker = P.maker ⊔ SimpleGraph.edge u v
  free_le : P'.free ≤ P.free
  taken : ¬ P'.free.Adj u v
  budget : (breakerClaims P P' u v).card ≤ q

/-! ### Threats, degrees, partners -/

/-- The partners `w` of `x` for which the pair `xw` must be closed when Maker plays `xy`:
`yw` is Maker's and `xw` is free. -/
noncomputable def threats [Fintype V] (P : Pos V) (x y : V) : Finset V :=
  univ.filter fun w => P.maker.Adj y w ∧ P.free.Adj x w

/-- `T(x,y)`, the number of threats if Maker plays the free pair `xy`. -/
noncomputable def numThreats [Fintype V] (P : Pos V) (x y : V) : ℕ :=
  (threats P x y).card + (threats P y x).card

/-- The degree of `x` in Maker's graph. -/
noncomputable def deg [Fintype V] (P : Pos V) (x : V) : ℕ :=
  (univ.filter fun w => P.maker.Adj x w).card

/-- The free partners of `x` that are left for claims at `x` when Maker plays `xy` and Breaker has
closed all threats. -/
noncomputable def partners [Fintype V] (P : Pos V) (x y : V) : Finset V :=
  univ.filter fun w => P.free.Adj x w ∧ w ≠ y ∧ ¬ P.maker.Adj y w

/-! ### The rule -/

/-- The integer parameters of the rule. In the note `D = ⌈δq⌉`, `Y = L³`, `g₀ = ⌊q/L⌋`, `g₁ = ⌊q/L²⌋`
with `L = ⌈ln n⌉`. -/
structure Params where
  /-- Breaker's claims per turn. -/
  q : ℕ
  /-- A vertex is heavy from degree `D` on. -/
  D : ℕ
  /-- A heavy vertex is young in its first `Y` HH turns. -/
  Y : ℕ
  /-- Claims for an end that enters. -/
  g₀ : ℕ
  /-- Claims for a young end against one that isn't young. -/
  g₁ : ℕ

/-- A position with the numbers that the rule keeps at each vertex. -/
structure State (V : Type*) extends Pos V where
  /-- The level `P(v)`. -/
  level : V → ℕ
  /-- The number of HH turns at `v` so far. -/
  hh : V → ℕ
  /-- `v` has had a sweep. -/
  swept : V → Prop

variable [Fintype V]

/-- `v` is heavy: its degree has reached `D`. -/
def Heavy (p : Params) (S : State V) (v : V) : Prop := p.D ≤ deg S.toPos v

/-- `v` has had fewer than `Y` HH turns. -/
def Young (p : Params) (S : State V) (v : V) : Prop := S.hh v < p.Y

/-- `x` and `y` are the two ends of the pair `uv`, in one order or the other. -/
def Ends (u v x y : V) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- The number `kx` of claims given to the end `x`, when the other end `y` gets `ky` and `c` claims
are left after the threats. `S` is the state before the turn and `S'` the state after it. -/
structure Share (p : Params) (S S' : State V) (c : ℕ) (x y : V) (kx ky : ℕ) : Prop where
  /-- HH turn: all `c` claims are given. -/
  total : Heavy p S x → Heavy p S y → kx + ky = c
  /-- HH turn, only `x` young. -/
  young : Heavy p S x → Heavy p S y → Young p S x → ¬ Young p S y → kx = p.g₁
  /-- HH turn, both or neither young: at least `⌊c/2⌋` for each end. -/
  half : Heavy p S x → Heavy p S y → (Young p S x ↔ Young p S y) → c / 2 ≤ kx
  /-- Only `x` was heavy: it gets everything but the `g₀` claims of an entering `y`. -/
  one : Heavy p S x → ¬ Heavy p S y → kx = c - if Heavy p S' y then p.g₀ else 0
  /-- `x` was light: it gets `g₀` claims if it enters now, otherwise none. -/
  light : ¬ Heavy p S x → kx = if Heavy p S' x then p.g₀ else 0

/-- `C` is the set of partners closed by `k` claims at `x`, after Maker's `xy` and Breaker's answers
to the threats: heavy partners first, by level, then any others. If `x` runs out of partners, the
other claims are skipped. -/
structure ClaimsAt (p : Params) (S S' : State V) (x y : V) (k : ℕ) (C : Finset V) : Prop where
  sub : C ⊆ partners S.toPos x y
  card_le : C.card ≤ k
  all_made : C.card = k ∨ C = partners S.toPos x y
  first : ∀ w ∈ C, ∀ w' ∈ partners S.toPos x y, w' ∉ C → Heavy p S' w' →
    Heavy p S' w ∧ S.level w' ≤ S.level w

/-- The turn is a sweep of its end `x`: both ends were heavy, and after the turn `x` has no free
heavy partner. -/
def Sweep (p : Params) (S S' : State V) (x y : V) : Prop :=
  Heavy p S x ∧ Heavy p S y ∧ ∀ w, S'.free.Adj x w → ¬ Heavy p S' w

/-- The level of the end `x` rises in this turn: a sweep, not the first one, and `x` isn't young. -/
def Rises (p : Params) (S S' : State V) (x y : V) : Prop :=
  Sweep p S S' x y ∧ S.swept x ∧ ¬ Young p S x

/-- One turn in which Breaker follows the rule. Maker plays `uv`; the end `x` is given `k x` claims
and closes its pairs to `C x`. -/
structure Turn (p : Params) (S S' : State V) (u v : V) (k : V → ℕ) (C : V → Finset V) : Prop where
  plain : PlainTurn p.q S.toPos S'.toPos u v
  /-- All threats are closed. -/
  answered : ∀ x y, Ends u v x y → ∀ w ∈ threats S.toPos x y, ¬ S'.free.Adj x w
  share : ∀ x y, Ends u v x y →
    Share p S S' (p.q - numThreats S.toPos x y) x y (k x) (k y)
  claims : ∀ x y, Ends u v x y → ClaimsAt p S S' x y (k x) (C x)
  closed : ∀ x y, Ends u v x y → ∀ w ∈ C x, ¬ S'.free.Adj x w
  hh_end : ∀ x y, Ends u v x y →
    S'.hh x = S.hh x + if Heavy p S x ∧ Heavy p S y then 1 else 0
  swept_end : ∀ x y, Ends u v x y → (S'.swept x ↔ S.swept x ∨ Sweep p S S' x y)
  level_end : ∀ x y, Ends u v x y →
    S'.level x = S.level x + if Rises p S S' x y then k y else 0
  other : ∀ w, w ≠ u → w ≠ v →
    S'.hh w = S.hh w ∧ (S'.swept w ↔ S.swept w) ∧ S'.level w = S.level w

/-- `N` turns from the empty board. `S t` is the state before turn `t`, counted from `0`. In turn `t`
Maker plays `u t`, `v t`. Nothing is asked of Maker. -/
structure Run (p : Params) (N : ℕ) (S : ℕ → State V) (u v : ℕ → V) (k : ℕ → V → ℕ)
    (C : ℕ → V → Finset V) : Prop where
  maker_start : (S 0).maker = ⊥
  free_start : (S 0).free = ⊤
  level_start : ∀ x, (S 0).level x = 0
  hh_start : ∀ x, (S 0).hh x = 0
  swept_start : ∀ x, ¬ (S 0).swept x
  turn : ∀ t < N, Turn p (S t) (S (t + 1)) (u t) (v t) (k t) (C t)

/-- `Q`: the vertices that are heavy in the state `S`. -/
noncomputable def heavySet (p : Params) (S : State V) : Finset V := univ.filter fun x => Heavy p S x

/-- There is room in the state `S` for Maker's pair `uv`: after the threats at least `2 g₀` claims are
left. -/
def Room (p : Params) (S : State V) (u v : V) : Prop := numThreats S.toPos u v + 2 * p.g₀ ≤ p.q

/-- The loss of `x` in the turn with ends `x`, `y`: the claims left after the threats that `x` isn't
given. -/
noncomputable def loss (p : Params) (S : State V) (k : V → ℕ) (x y : V) : ℕ :=
  p.q - numThreats S.toPos x y - k x

/-- `Λ(b)` after `N` turns: the sum of the losses of `b` over the turns before which `b` was heavy. -/
noncomputable def totalLoss (p : Params) (N : ℕ) (S : ℕ → State V) (u v : ℕ → V) (k : ℕ → V → ℕ)
    (b : V) : ℕ :=
  ∑ t ∈ range N, if Heavy p (S t) b then
    (if b = u t then loss p (S t) (k t) b (v t) else 0) +
    (if b = v t then loss p (S t) (k t) b (u t) else 0) else 0

end SmallHeavy
