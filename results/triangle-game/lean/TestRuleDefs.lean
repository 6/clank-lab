import SlowTests
import StarDefs

/-!
# The rule of the counting lemma in the plain game: definitions

Definitions only. The plain game is that of `PlainGame.lean`; threats and degrees are those of
`SmallHeavyDefs.lean`; `freeAfter` (the free pairs after Maker's pair and the closed threats) is that of
`RuleRDefs.lean`; the direct claims `Direct` are those of `StarDefs.lean` (here with a board without queues), and
`val` is that of `SlowTests.lean`.
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run
open StarTwins (Board Direct)
open scoped Classical

/-- The play as the tests see it: Maker's pairs, latest first, each with the position right after it (before
Breaker's answer). The positions after Breaker's answers can be read off, too: undo Maker's next pair. -/
abbrev Hist (V : Type*) := List ((V × V) × Pos V)

variable {V S : Type*}

/-- The free pairs when the weights were taken last: right after Maker's latest pair, at first all pairs. -/
def lastFree : Hist V → SimpleGraph V
  | [] => ⊤
  | x :: _ => x.2.free

/-- The data of the rule: the bias `q`, `η`, `θ`, the family of tests `S` with the weight `test s H f` of the pair
`f` after the history `H`, and for the rows (`inl v`) and the tests (`inr s`) the exponents `κ`, the rises `ℓ` that
are paid for in each turn, and the weights `w₀` at the start. -/
structure Params (V S : Type*) where
  q : ℕ
  η : ℝ
  θ : ℝ
  test : S → Hist V → Sym2 V → ℝ
  κ : V ⊕ S → ℝ
  ℓ : V ⊕ S → ℝ
  w₀ : V ⊕ S → ℝ

/-- The weights after the history `H`: `1` at the pairs of `v` for the row `v`; for a test its own weight at the
pairs that were free when the weights were taken, else `0`. -/
noncomputable def weight (p : Params V S) (H : Hist V) : V ⊕ S → Sym2 V → ℝ :=
  Sum.elim (fun v f => if v ∈ f then 1 else 0) fun s f => if f ∈ (lastFree H).edgeSet then p.test s H f else 0

/-- A position with the history, the weights `w` and the numbers `P` of the rows and tests. -/
structure State (V S : Type*) extends Pos V where
  hist : Hist V
  w : V ⊕ S → ℝ
  num : V ⊕ S → ℝ

/-- The state before the first turn. -/
def begin (p : Params V S) : State V S := ⟨⟨⊥, ⊤⟩, [], p.w₀, fun _ => 0⟩

/-- The history after Maker takes `uv`. -/
def grow (H : Hist V) (P : Pos V) (u v : V) : Hist V := ((u, v), take P (u, v)) :: H

/-- The weight factors for the next turn. -/
noncomputable def fade (p : Params V S) (w : V ⊕ S → ℝ) : V ⊕ S → ℝ := fun τ => w τ * (1 - p.q * p.ℓ τ * p.κ τ)

variable [Fintype V]

/-- The pairs of `G` that aren't in `G'`. -/
noncomputable def closed (G G' : SimpleGraph V) : Finset (Sym2 V) :=
  univ.filter fun f => f ∈ G.edgeSet ∧ f ∉ G'.edgeSet

/-- `c`, the claims left after the threats. -/
noncomputable def left (q : ℕ) (P : Pos V) (u v : V) : ℕ := q - numThreats P u v

variable [Fintype S]

/-- `c` best claims, one by one: each on a free pair of largest value `val = Σ w κ e^(κ P) g` on the whole board; it
lowers each number by the weight of the pair. If no pair is free, the rest is skipped. -/
inductive Best (w κ : V ⊕ S → ℝ) (g : V ⊕ S → Sym2 V → ℝ) :
    ℕ → SimpleGraph V → (V ⊕ S → ℝ) → SimpleGraph V → (V ⊕ S → ℝ) → Prop
  | done (G : SimpleGraph V) (P : V ⊕ S → ℝ) : Best w κ g 0 G P G P
  | skip (c : ℕ) (G : SimpleGraph V) (P : V ⊕ S → ℝ) (h : ∀ x y, ¬ G.Adj x y) : Best w κ g c G P G P
  | step {c : ℕ} {G G' : SimpleGraph V} {P P' : V ⊕ S → ℝ} (f : Sym2 V) (free : f ∈ G.edgeSet)
      (largest : ∀ f' ∈ G.edgeSet, SlowTests.val w κ g P f' ≤ SlowTests.val w κ g P f)
      (rest : Best w κ g c (G.deleteEdges {f}) (fun τ => P τ - g τ f) G' P') : Best w κ g (c + 1) G P G' P'

/-- One turn after Maker's pair `uv`. All threats are closed; `c` claims are left. The numbers rise by
`(1 - η) c · g(uv)` with the weights taken before; then the weights are taken again. Then come up to `⌊θ c / 2⌋`
direct claims at `u`, as many at `v` (fewer only if the end has no free pair left), and the rest are best claims.
Each claim lowers the numbers by its weight. At last negative numbers are set to `0`. -/
structure Turn (p : Params V S) (S₀ S₁ : State V S) (u v : V) : Prop where
  free_uv : S₀.free.Adj u v
  enough : numThreats S₀.toPos u v ≤ p.q
  maker_eq : S₁.maker = S₀.maker ⊔ SimpleGraph.edge u v
  hist_eq : S₁.hist = grow S₀.hist S₀.toPos u v
  w_eq : S₁.w = fade p S₀.w
  claims : ∃ k₁ k₂ B₁ B₂ Pb,
    Direct S₁.maker u ⌊p.θ * left p.q S₀.toPos u v / 2⌋₊ k₁
      ⟨RuleR.freeAfter S₀.toPos u v, fun _ => 0⟩ B₁ ∧
    Direct S₁.maker v ⌊p.θ * left p.q S₀.toPos u v / 2⌋₊ k₂ B₁ B₂ ∧
    Best S₁.w p.κ (weight p S₁.hist) (left p.q S₀.toPos u v - k₁ - k₂) B₂.free
      (fun τ => S₀.num τ + (1 - p.η) * left p.q S₀.toPos u v * weight p S₀.hist τ s(u, v) -
        ∑ f ∈ closed (RuleR.freeAfter S₀.toPos u v) B₂.free, weight p S₁.hist τ f) S₁.free Pb ∧
    S₁.num = fun τ => max 0 (Pb τ)

/-- `N` turns from the empty board. In turn `t`, counted from `0`, Maker plays `u t`, `v t`. -/
structure Run (p : Params V S) (N : ℕ) (St : ℕ → State V S) (u v : ℕ → V) : Prop where
  start : St 0 = begin p
  turn : ∀ t < N, Turn p (St t) (St (t + 1)) (u t) (v t)

/-- `c` in turn `t`. -/
noncomputable def cl (q : ℕ) (St : ℕ → State V S) (u v : ℕ → V) (t : ℕ) : ℕ := left q (St t).toPos (u t) (v t)

/-- Breaker's claims in turn `t` (without the threats). -/
noncomputable def claims (St : ℕ → State V S) (u v : ℕ → V) (t : ℕ) : Finset (Sym2 V) :=
  closed (RuleR.freeAfter (St t).toPos (u t) (v t)) (St (t + 1)).free

/-! ### The condition on the tests -/

/-- The plays on which the tests must be slow: Breaker has closed all threats and `q` pairs in each turn (all, if
there were fewer), and he had at least `c₀ q` claims. `H` is the history and `P` the position before Maker's next
pair. -/
inductive Seen (q : ℕ) (c₀ : ℝ) : Hist V → Pos V → Prop
  | start : Seen q c₀ [] ⟨⊥, ⊤⟩
  | turn {H : Hist V} {P P' : Pos V} (u v : V) (before : Seen q c₀ H P) (free : P.free.Adj u v)
      (many : c₀ * q ≤ left q P u v) (enough : numThreats P u v ≤ q)
      (maker : P'.maker = P.maker ⊔ SimpleGraph.edge u v) (threats : P'.free ≤ RuleR.freeAfter P u v)
      (budget : (freePairs P').card = (freePairs (take P (u, v))).card - q) :
      Seen q c₀ (grow H P u v) P'

/-- From one evaluation to the next (each right after a pair of Maker) the weight of a pair that is still free
rises by at most `L / q`. It may fall at will. -/
def Slow (q : ℕ) (c₀ L : ℝ) (g : Hist V → Sym2 V → ℝ) : Prop :=
  ∀ H P, Seen q c₀ H P → ∀ u v, P.free.Adj u v → ∀ f ∈ (take P (u, v)).free.edgeSet,
    g (grow H P u v) f ≤ g H f + L / q

/-! ### The rule as a strategy of the plain game -/

/-- A state after Maker's pair `m`: Breaker has claimed `q` free pairs (all, if there are fewer), and if `m`
was free and makes at most `q` threats, he has played a turn of the rule. -/
structure Next (p : Params V S) (S₀ : State V S) (m : V × V) (S₁ : State V S) : Prop where
  maker_eq : S₁.maker = (take S₀.toPos m).maker
  free_le : S₁.free ≤ (take S₀.toPos m).free
  budget : (freePairs S₁.toPos).card = (freePairs (take S₀.toPos m)).card - p.q
  rule : S₀.free.Adj m.1 m.2 → numThreats S₀.toPos m.1 m.2 ≤ p.q → Turn p S₀ S₁ m.1 m.2

/-- The state after Maker's pairs in the list (latest first). -/
noncomputable def track (p : Params V S) : List (V × V) → State V S
  | [] => begin p
  | m :: h => if H : ∃ S₁, Next p (track p h) m S₁ then H.choose else track p h

/-- Breaker's strategy: the pairs claimed on the way from `track p h` to `track p (m :: h)`. -/
noncomputable def rule (p : Params V S) : Strategy V
  | [] => ∅
  | m :: h => freePairs (take (track p h).toPos m) \ freePairs (track p (m :: h)).toPos

end TestRule
