import Et0l.Geometry.Edge.Basic
import Et0l.Geometry.Routing

/-!
# The two tracks of an edge: the statement

Appendix H of the paper. An end of an edge is described in coordinates in which its base point
is `1`. Case A and Case B are treated together: `L` is a finite piece of the half in Case A and
the line in Case B, and `D true`, `D false` are the two terminals. All bounds at an end are
collected in `Bd`, so a number that depends on `Bd` only does not depend on the other end.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ}

/-- The numbers that belong to an end. -/
structure Bd where
  /-- the scale -/
  s : ℕ
  /-- the radius in `SeesOne` -/
  Δ : ℕ
  /-- bound for the lengths of the steps -/
  l : ℕ
  /-- polynomial bound for the number of points in balls -/
  c : ℕ
  e : ℕ
  /-- radius in which the base point is linked to the points of `clear` -/
  q : ℕ
  /-- points of the half within `r` of `L` have index at most `far r` -/
  far : ℕ → ℕ

/-- The piece `L` with its terminals. -/
structure IsEnd (φ : Fin k → G) (H : Subgroup G) (β : Bd) (L : Set G) (D : Bool → Set G) :
    Prop where
  one_mem : 1 ∈ L
  conn : ∀ g ∈ L, Link (cay φ) L 1 g
  sub : ∀ b, D b ⊆ L
  ne : ∀ b, (D b).Nonempty
  D_conn : ∀ b, ∀ g ∈ D b, ∀ h ∈ D b, Link (cay φ) (D b) g h
  poly : ∀ x t, {g | g ∈ L ∧ dst φ x g ≤ t}.encard ≤ (β.c * (t + 1) ^ β.e : ℕ)
  term_far : ∀ g ∈ D true, ∀ h ∈ D false, 10000 * β.s < dst φ g h
  /-- from some point of `H` outside the ball of radius `Δ` about `x` one reaches a terminal
  outside the ball of radius `4000 s` -/
  clear : ∀ x, ∃ q ∈ H, Link (cay φ) {g | g ∈ L ∧ dst φ 1 g ≤ β.q} 1 q ∧ β.Δ < dst φ x q ∧
    ∃ b, ∃ g ∈ D b, Link (cay φ) {g | g ∈ L ∧ 4000 * β.s < dst φ x g} q g
  /-- a terminal with more than one point does not separate the other one from the base point -/
  nbhd : ∀ b, (∃ x, D b = {x}) ∨
    ∃ g ∈ D (!b), Link (cay φ) {g | g ∈ L ∧ ∀ d ∈ D b, 4000 * β.s < dst φ d g} g 1

/-- A half: the values `u 0, …, u n` of the prefixes of a word of size `n`. -/
structure IsHalf (φ : Fin k → G) (H : Subgroup G) (β : Bd) (L : Set G) (D : Bool → Set G)
    (n : ℕ) (u : ℕ → G) : Prop where
  zero : u 0 = 1
  mem : u n ∈ H
  step : ∀ i < n, dst φ (u i) (u (i + 1)) ≤ β.l
  poly : ∀ x t, {i | i ≤ n ∧ dst φ x (u i) ≤ t}.encard ≤ (β.c * (t + 1) ^ β.e : ℕ)
  far : ∀ r, ∀ i ≤ n, ∀ g ∈ L, dst φ g (u i) ≤ r → i ≤ β.far r
  nbhd : ∀ b, (∃ x, D b = {x}) ∨ ∀ i ≤ n, ∀ d ∈ D b, 4000 * β.s + β.l < dst φ d (u i)

/-- What is chosen at an end before the other end is known. The members of the family are the
possible positions of the anchor. -/
structure EndFam (φ : Fin k → G) where
  β : Bd
  H : Subgroup G
  ι : Type
  ne : Nonempty ι
  L : ι → Set G
  D : ι → Bool → Set G
  s_pos : 0 < β.s
  le : 4000 * β.s ≤ β.Δ
  sees : SeesOne φ H (4000 * β.s) β.Δ
  isEnd : ∀ i, IsEnd φ H β (L i) (D i)

/-- The member `i` looks like the member `i₀` in the ball of radius `m`. -/
def EndFam.Agree {φ : Fin k → G} (E : EndFam φ) (i₀ : E.ι) (m : ℕ) (i : E.ι) : Prop :=
  ∀ g, dst φ 1 g ≤ m → (g ∈ E.L i ↔ g ∈ E.L i₀) ∧ ∀ b, g ∈ E.D i b ↔ g ∈ E.D i₀ b

/-- The two tracks of an edge. The ends are `false` and `true`, with base points `y`. The track
`T τ` ends at `v` in the terminal with the sign `xor (σ v) τ`. The number `Rg` belongs to the
edge and `R v` to the end `v`. -/
structure Tracks (φ : Fin k → G) (n t Rg : ℕ) (β : Bool → Bd) (R : Bool → ℕ)
    (D : Bool → Bool → Set G) (y : Bool → G) (u : Bool → ℕ → G) (σ : Bool → Bool)
    (T : Bool → Set G) : Prop where
  finite : ∀ τ, (T τ).Finite
  link : ∀ τ, ∃ a : Bool → G, (∀ v, a v ∈ D v (xor (σ v) τ) ∧ dst φ 1 (a v) ≤ R v) ∧
    Link (cay φ) (T τ) (y false * a false) (y true * a true)
  tube : ∀ τ, ∀ g ∈ T τ, ∃ v, ∃ i ≤ n, dst φ (y v * u v i) g ≤ Rg
  tube_near : ∀ τ v, ∀ g ∈ T τ, dst φ (y v) g ≤ t → ∃ i ≤ n, dst φ (y v * u v i) g ≤ R v
  apart : ∀ g ∈ T false, ∀ h ∈ T true, (β false).s < dst φ g h
  apart_near : ∀ v, ∀ g ∈ T false, ∀ h ∈ T true, dst φ (y v) g ≤ t → (β v).s < dst φ g h
  /-- a track avoids the terminals used by the other one -/
  apart_term : ∀ τ v, ∀ g ∈ T τ, dst φ (y v) g ≤ t → ∀ d ∈ D v (xor (σ v) !τ),
    (β v).s < dst φ g (y v * d)

/-- Appendix H. -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ →
    ∃ (m R : EndFam φ → ℕ) (i₀ : ∀ E : EndFam φ, E.ι),
    ∀ E : Bool → EndFam φ, (E false).β.s < (E true).β.s → (E false).β.Δ ≤ (E true).β.Δ →
      (E true).H ≤ (E false).H → ∀ κ : ℕ → ℕ, ∃ Rg, ∀ t, ∃ n₀, ∀ n, n₀ ≤ n →
    ∀ (i : ∀ v, (E v).ι), (∀ v, (E v).Agree (i₀ (E v)) (m (E v)) (i v)) →
    ∀ (y : Bool → G) (u : Bool → ℕ → G),
      (∀ v, IsHalf φ (E v).H (E v).β ((E v).L (i v)) ((E v).D (i v)) n (u v)) →
      y false * u false n = y true * u true n →
      (∀ r, ∀ a ≤ n, ∀ b ≤ n, dst φ (y false * u false a) (y true * u true b) ≤ r →
        (n - a) + (n - b) ≤ κ r) →
    ∃ σ T, σ false = true ∧
      Tracks φ n t Rg (fun v => (E v).β) (fun v => R (E v)) (fun v => (E v).D (i v)) y u σ T

/-- What this piece has to prove. -/
def Goal : Prop := Routing.TwoPathsInput → Statement

end Et0l.Edge
