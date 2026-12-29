import Mathlib

/-!
# Two separated paths near a given set: the statement

Proposition E.2 of the paper. A graph with edge lengths is a simple graph `Y` with a function
`len` on its edges. All distances are expressed by `Near`: two vertices are at distance at most
`r` if some walk between them has length at most `r`. The constant `K` of the paper is 1000 and
`L` is 100000.
-/

namespace Et0l.Routing

/-- A metric space in which each two points are joined by a geodesic. -/
def IsGeodesicSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- Cited input. Georgakopoulos and Papasoglu, *Graph minors and metric spaces*,
Combinatorica 45 (2025), article 33, Theorem 8.1, for geodesic metric spaces, without its last
sentence on the choice of the end points. -/
def TwoPathsInput : Prop :=
  ∀ (X : Type) [MetricSpace X], IsGeodesicSpace X → ∀ (A Z : Set X) (K : ℝ), 0 < K →
    (∃ S : Set X, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ K) ∧
      ∀ a ∈ A, ∀ z ∈ Z, ∀ γ : Path a z, ∃ t, γ t ∈ S) ∨
    ∃ a ∈ A, ∃ z ∈ Z, ∃ a' ∈ A, ∃ z' ∈ Z, ∃ (γ : Path a z) (γ' : Path a' z'),
      ∀ s t, K / 272 ≤ dist (γ s) (γ' t)

variable {V : Type} {Y : SimpleGraph V}

/-- The length of a walk. -/
def walkLen (len : Sym2 V → ℚ) {u v : V} (w : Y.Walk u v) : ℚ := (w.edges.map len).sum

/-- `u` and `v` have distance at most `r`. -/
def Near (Y : SimpleGraph V) (len : Sym2 V → ℚ) (r : ℚ) (u v : V) : Prop :=
  ∃ w : Y.Walk u v, walkLen len w ≤ r

/-- Two sets of vertices have distance greater than `r`. -/
def Far (Y : SimpleGraph V) (len : Sym2 V → ℚ) (r : ℚ) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ Near Y len r a b

/-- The hypotheses of the proposition. The terminals `D 0`, `D 1` are `A₁`, `A₂` of the paper and
`D 2`, `D 3` are `Z₁`, `Z₂`. -/
structure Setup (Y : SimpleGraph V) (len : Sym2 V → ℚ) (C : Set V) (D : Fin 4 → Set V)
    (δ : ℕ) (lam : ℚ) (c p : ℕ) : Prop where
  conn : Y.Connected
  degree : ∀ v, (Y.neighborSet v).encard ≤ δ
  lam_pos : 0 < lam
  lam_le : ∀ e ∈ Y.edgeSet, lam ≤ len e
  le_one : ∀ e ∈ Y.edgeSet, len e ≤ 1
  finite_len : (len '' Y.edgeSet).Finite
  core_conn : (Y.induce C).Connected
  /-- the ball of radius `t` contains at most `c (t + 1) ^ p` vertices of `C` -/
  poly : ∀ y, ∀ t : ℕ, {x | x ∈ C ∧ Near Y len t y x}.encard ≤ (c * (t + 1) ^ p : ℕ)
  sub : ∀ i, D i ⊆ C
  term_conn : ∀ i, (Y.induce (D i)).Connected
  term_far : ∀ i j, i ≠ j → Far Y len 10000 (D i) (D j)
  /-- (R1): no ball of radius `3K` separates -/
  ball : ∀ y, ∃ a ∈ D 0 ∪ D 1, ∃ z ∈ D 2 ∪ D 3, ∃ w : Y.Walk a z,
    ∀ x ∈ w.support, x ∈ C ∧ ¬ Near Y len 3000 y x
  /-- (R2): no neighborhood of radius `3K` of a terminal separates -/
  nbhd : ∀ i, ∃ a ∈ D 0 ∪ D 1, ∃ z ∈ D 2 ∪ D 3, ∃ w : Y.Walk a z,
    ∀ x ∈ w.support, x ∈ C ∧ ∀ y ∈ D i, ¬ Near Y len 3000 y x

/-- The hypotheses of the local addition, for a set `Ω` and a radius `σ`. -/
structure Local (Y : SimpleGraph V) (len : Sym2 V → ℚ) (C Ω : Set V) (σ : ℕ)
    (lam : ℚ) (c p : ℕ) : Prop where
  lam_pos : 0 < lam
  lam_le : ∀ y, (∃ o ∈ Ω, Near Y len σ o y) → ∀ x, Y.Adj y x → lam ≤ len s(y, x)
  poly : ∀ y, (∃ o ∈ Ω, Near Y len σ o y) → ∀ t ≤ σ,
    {x | x ∈ C ∧ Near Y len t y x}.encard ≤ (c * (t + 1) ^ p : ℕ)

/-- Proposition E.2. The number `M` depends only on `δ, lam, c, p`, the number `m'` only on
`δ` and the local constants, and `σ₀` on both. One pair of paths serves all `Ω`. -/
def Statement : Prop :=
  ∃ (M m' : ℕ → ℚ → ℕ → ℕ → ℕ) (σ₀ : ℕ → ℚ → ℕ → ℕ → ℚ → ℕ → ℕ → ℕ),
    ∀ (V : Type) [Countable V] (Y : SimpleGraph V) (len : Sym2 V → ℚ) (C : Set V)
      (D : Fin 4 → Set V) (δ : ℕ) (lam : ℚ) (c p : ℕ), Setup Y len C D δ lam c p →
    ∃ j j' : Fin 4, ((j = 2 ∧ j' = 3) ∨ (j = 3 ∧ j' = 2)) ∧
    ∃ a ∈ D 0, ∃ z ∈ D j, ∃ a' ∈ D 1, ∃ z' ∈ D j', ∃ (P : Y.Walk a z) (Q : Y.Walk a' z'),
      Far Y len 1 {x | x ∈ P.support} {x | x ∈ Q.support} ∧
      Far Y len 1 {x | x ∈ P.support} (D 1 ∪ D j') ∧
      Far Y len 1 {x | x ∈ Q.support} (D 0 ∪ D j) ∧
      (∀ x, x ∈ P.support ∨ x ∈ Q.support → ∃ y ∈ C, Near Y len (100000 + M δ lam c p) y x) ∧
      ∀ (Ω : Set V) (σ : ℕ) (lam' : ℚ) (c' p' : ℕ), Local Y len C Ω σ lam' c' p' →
        σ₀ δ lam c p lam' c' p' ≤ σ →
        ∀ x, x ∈ P.support ∨ x ∈ Q.support → (∃ o ∈ Ω, Near Y len (σ / 2) o x) →
          ∃ y ∈ C, Near Y len (100000 + m' δ lam' c' p') y x

/-- What this piece has to prove. -/
def Goal : Prop := TwoPathsInput → Statement

end Et0l.Routing
