import Chance
import PlainGame

/-!
# The chance tests: definitions

Definitions only. `Q` is the cap on the degrees, `n = card V`. A history is the list of Maker's edges, latest first,
as in `PlainGame`.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

variable {V : Type*} [Fintype V]

/-- All neighbours of `z` in a history. -/
noncomputable def nbrs (h : List (V × V)) (z : V) : Finset V :=
  univ.filter fun v => (z, v) ∈ h ∨ (v, z) ∈ h

/-- `N^Q(z)`, the first `Q` neighbours of `z`: a new neighbour is entered as long as there are fewer than `Q`. -/
noncomputable def first (Q : ℕ) : List (V × V) → V → Finset V
  | [], _ => ∅
  | m :: h, z =>
    if (first Q h z).card < Q then
      if z = m.1 then insert m.2 (first Q h z) else if z = m.2 then insert m.1 (first Q h z) else first Q h z
    else first Q h z

/-- `F(w)`, the vertices joined to `w` by a free pair. -/
noncomputable def fr (F : SimpleGraph V) (w : V) : Finset V := univ.filter fun v => F.Adj w v

/-- The class `V_k` of a cut. -/
noncomputable def cls {m : ℕ} (cut : V → Fin (m + 1)) (k : Fin (m + 1)) : Finset V := univ.filter fun v => cut v = k

/-- `X(w,z) = (1/Q) Σ_{k ≥ 1} (|N(z) ∩ V_k ∩ F(w)| - |N(z) ∩ V_k| |F(w) ∩ V_k| / |V_k|)⁺`. The class `V_0` is left out. -/
noncomputable def X {m : ℕ} (Q : ℕ) (cut : V → Fin (m + 1)) (h : List (V × V)) (F : SimpleGraph V) (w z : V) : ℝ :=
  exc (first Q h) (cls cut) (univ.erase 0) (fr F w) z / Q

/-- `φ`: `0` below `ν`, `1` above `2ν`, linear between. -/
noncomputable def ramp (ν x : ℝ) : ℝ := max 0 (min 1 (x / ν - 1))

/-- The name of a pair of tests: a set `W'` and a cut of `V` into `V_0, …, V_m`. Each class but `V_0` has at least
`b₁ n` vertices, or is empty. (So a cut into fewer than `m` classes has a name as well.) -/
abbrev Name (V : Type*) [Fintype V] (m : ℕ) (b₁ : ℝ) :=
  {p : Finset V × (V → Fin (m + 1)) //
    ∀ k ≠ 0, cls p.2 k = ∅ ∨ b₁ * Fintype.card V ≤ ((cls p.2 k).card : ℝ)}

/-- `X` for `star = false`, `X*` for `star = true`. -/
noncomputable def XX {m : ℕ} (Q : ℕ) (cut : V → Fin (m + 1)) (star : Bool) (h : List (V × V)) (F : SimpleGraph V)
    (w z : V) : ℝ := if star then X Q cut h F z w else X Q cut h F w z

/-- The weight at the pair `wz` if `w ∈ W'`, `z ∉ W'` and `wz` is free, else `0`. -/
noncomputable def half {m : ℕ} (Q : ℕ) (ν : ℝ) (W' : Finset V) (cut : V → Fin (m + 1)) (star : Bool)
    (h : List (V × V)) (F : SimpleGraph V) (w z : V) : ℝ :=
  if w ∈ W' ∧ z ∉ W' ∧ F.Adj w z then ramp ν (XX Q cut star h F w z) else 0

/-- The two chance tests of a name, as weights of the unordered pairs. At most one of the two terms isn't `0`. -/
noncomputable def wt {m : ℕ} {b₁ : ℝ} (Q : ℕ) (ν : ℝ) (τ : Name V m b₁ × Bool) (h : List (V × V))
    (F : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => half Q ν τ.1.1.1 τ.1.1.2 τ.2 h F x y + half Q ν τ.1.1.1 τ.1.1.2 τ.2 h F y x,
    fun _ _ => add_comm _ _⟩

/-- The pairs that are free in `F` and not in `F'`. -/
noncomputable def lost (F F' : SimpleGraph V) : Finset (Sym2 V) :=
  univ.filter fun f => f ∈ F.edgeSet ∧ f ∉ F'.edgeSet

/-- Maker's edges before turn `t`, latest first. -/
def hist (e : ℕ → V × V) : ℕ → List (V × V)
  | 0 => []
  | t + 1 => e t :: hist e t

/-- The free pairs right after Maker's edge of turn `t`. -/
def mid (P : ℕ → Pos V) (e : ℕ → V × V) (t : ℕ) : SimpleGraph V :=
  (PlainGame.take (P t) (e t)).free

/-- **The weights that the rule uses.** `used 0` is taken at the start, `used (t + 1)` right after Maker's edge of
turn `t`: with this edge, before Breaker's answer. It is used for Breaker's claims in turn `t` and at Maker's edge of
turn `t + 1`. -/
noncomputable def used {m : ℕ} {b₁ : ℝ} (Q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) :
    ℕ → Name V m b₁ × Bool → Sym2 V → ℝ
  | 0, τ => wt Q ν τ [] (P 0).free
  | t + 1, τ => wt Q ν τ (hist e (t + 1)) (mid P e t)

/-- The true weight just before Maker's edge of turn `t`. -/
noncomputable def now {m : ℕ} {b₁ : ℝ} (Q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (t : ℕ)
    (τ : Name V m b₁ × Bool) : Sym2 V → ℝ := wt Q ν τ (hist e t) (P t).free

/-- The slope: `L = (1 + 2 b₂ / b₁) / ν`. -/
noncomputable def slope (b₁ b₂ ν : ℝ) : ℝ := (1 + 2 * b₂ / b₁) / ν

end ChanceTest
