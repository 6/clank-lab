import Et0l.Defs

/-!
# The interface between the geometry and the tree argument

`Families` and `Tour` record what the geometric construction supplies for one finite complete
binary tree. `HasTours` is Definition 2.1 of the paper, "the group admits tours".
-/

namespace Et0l

/-- Vertices of the binary tree. The root is `[]` and the children of `v` are `b :: v`. -/
abbrev Vtx := List Bool

/-- An edge is named by its lower vertex `c`. The dart `(c, true)` goes down to `c`,
the dart `(c, false)` goes up from `c`. -/
abbrev Dart := Vtx × Bool

def Dart.src (d : Dart) : Vtx := if d.2 then d.1.tail else d.1
def Dart.tgt (d : Dart) : Vtx := if d.2 then d.1 else d.1.tail

/-- A port is an end of an edge: `(c, true)` is the lower end, `(c, false)` the upper end. -/
abbrev Port := Vtx × Bool

def Port.vtx (p : Port) : Vtx := if p.2 then p.1 else p.1.tail

/-- The depth-first tour below `v` of the tree with `k` further levels. `o v` is the child
visited first. -/
def dfs (o : Vtx → Bool) : ℕ → Vtx → List Dart
  | 0, _ => []
  | k + 1, v =>
      (o v :: v, true) :: dfs o k (o v :: v) ++
        ((o v :: v, false) :: ((!o v) :: v, true) :: dfs o k ((!o v) :: v) ++ [((!o v) :: v, false)])

/-- A nonroot vertex of the tree of height `H`, that is, an edge. -/
def IsEdge (H : ℕ) (c : Vtx) : Prop := c ≠ [] ∧ c.length ≤ H

variable {A G : Type*} [Group G]

/-- `z` is a product of one or two terms from the listed ports, with spacers of length `≤ ρ`.
`tm p` is the set of terms of the port `p`. -/
def IsProd (φ : A → G) (tm : Port → Set G) (ρ : ℕ) : List Port → G → Prop
  | [p], z => ∃ b₀ b₁ t, wlen φ b₀ ≤ ρ ∧ wlen φ b₁ ≤ ρ ∧ t ∈ tm p ∧ z = b₀ * t * b₁
  | [p, q], z => ∃ b₀ b₁ b₂ t t', wlen φ b₀ ≤ ρ ∧ wlen φ b₁ ≤ ρ ∧ wlen φ b₂ ≤ ρ ∧
      t ∈ tm p ∧ t' ∈ tm q ∧ z = b₀ * t * b₁ * t' * b₂
  | _, _ => False

/-- If both products have two terms, the later family stands on the same side. -/
def SameSide (idx : Port → ℕ) : List Port → List Port → Prop
  | [p, q], [p', q'] => (idx p < idx q ↔ idx p' < idx q')
  | _, _ => True

/-- The families, anchors and widths for a tree of height `H`, with `n ^ P` words at scale `n`. -/
structure Families (φ : A → G) (H P : ℕ) (rank : Vtx → ℕ) where
  /-- anchors -/
  a : Port → G
  /-- order of the families -/
  idx : Port → ℕ
  /-- widths -/
  T : ℕ → ℕ
  /-- spacer bounds -/
  R : ℕ → ℕ
  /-- surviving scales -/
  scales : Set ℕ
  /-- `U p n k i` is the value of the prefix of size `i` of the word number `k` -/
  U : Port → (n : ℕ) → Fin (n ^ P) → ℕ → G
  scales_infinite : scales.Infinite
  T_mono : StrictMono T
  R_mono : Monotone R
  U_zero : ∀ p n k, U p n k 0 = 1
  U_inj : ∀ p, ∀ n ∈ scales, Function.Injective fun k => U p n k n
  a_le : ∀ p : Port, IsEdge H p.1 → wlen φ (a p) ≤ R (rank p.vtx)
  /-- Equal products over disjoint sets of families of stages `≤ j` are short. -/
  inter : ∀ j, ∀ n ∈ scales, ∀ ps qs : List Port, ∀ z,
    (∀ p ∈ ps ++ qs, IsEdge H p.1 ∧ rank p.vtx ≤ j) → (ps ++ qs).Nodup → SameSide idx ps qs →
    IsProd φ (fun p => {t | ∃ k, ∃ i ≤ n, ∃ i' ≤ n, t = (U p n k i)⁻¹ * U p n k i'}) (2 * R j) ps z →
    IsProd φ (fun p => {t | ∃ k, ∃ i ≤ n, ∃ i' ≤ n, t = (U p n k i)⁻¹ * U p n k i'}) (2 * R j) qs z →
    wlen φ z < T (j + 1)
  /-- Two points on different halves at one vertex that are close to each other are close to the
  vertex. -/
  near : ∀ ρ, ∃ t, ∀ n ∈ scales, ∀ p q : Port, IsEdge H p.1 → IsEdge H q.1 → p.vtx = q.vtx → p ≠ q →
    ∀ k l, ∀ i ≤ n, ∀ i' ≤ n, ∀ b b', wlen φ b ≤ ρ → wlen φ b' ≤ ρ →
      wlen φ ((a p * U p n k i * b)⁻¹ * (a q * U q n l i' * b')) ≤ ρ →
      wlen φ (a p * U p n k i * b) ≤ t ∧ wlen φ (a q * U q n l i' * b') ≤ t

namespace Families

variable {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ} (F : Families φ H P rank)

/-- The displacement along the edge `c`, downwards. -/
def g (n : ℕ) (x : Port → Fin (n ^ P)) (c : Vtx) : G :=
  F.a (c, false) * F.U (c, false) n (x (c, false)) n *
    (F.U (c, true) n (x (c, true)) n)⁻¹ * (F.a (c, true))⁻¹

/-- The origin of a vertex. -/
def origin (n : ℕ) (x : Port → Fin (n ^ P)) : Vtx → G
  | [] => 1
  | b :: v => origin n x v * F.g n x (b :: v)

/-- The point of the half `p` with index `i` and spacer `b`. -/
def half (n : ℕ) (x : Port → Fin (n ^ P)) (p : Port) (i : ℕ) (b : G) : G :=
  F.origin n x p.vtx * F.a p * F.U p n (x p) i * b

end Families

/-- A tour for one choice `x` of words: the slots in the order of a depth-first tour. -/
structure Tour {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ} (F : Families φ H P rank)
    (n : ℕ) (x : Port → Fin (n ^ P)) where
  /-- the first child visited -/
  o : Vtx → Bool
  /-- the words of the slots -/
  sl : ℕ → List A
  /-- the points at which the slots start -/
  st : ℕ → G
  st_succ : ∀ i, st (i + 1) = st i * eval φ (sl i)
  two_le : ∀ i, 2 ≤ (sl i).length
  closed : st (dfs o H []).length = st 0

namespace Tour

variable {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ} {F : Families φ H P rank}
  {n : ℕ} {x : Port → Fin (n ^ P)} (τ : Tour F n x)

/-- number of slots -/
def N : ℕ := (dfs τ.o H []).length
/-- the dart of slot `i` -/
def dart (i : ℕ) : Dart := (dfs τ.o H []).getD i ([], true)
/-- the point after `k` letters of slot `i` -/
def pt (i k : ℕ) : G := τ.st i * eval φ ((τ.sl i).take k)
/-- the word of the tour -/
def word : List A := (List.range τ.N).flatMap τ.sl

/-- Slot `i'` follows slot `i` at the vertex `v`, in the cyclic order. -/
def Follows (v : Vtx) (i i' : ℕ) : Prop :=
  (τ.dart i).tgt = v ∧ (τ.dart i').src = v ∧ (i' = i + 1 ∨ (i + 1 = τ.N ∧ i' = 0))

/-- The metric properties of a tour. The local properties are asserted in balls of radius `t`. -/
structure Good (t : ℕ) : Prop where
  /-- the corners -/
  start : ∀ i < τ.N, ∃ b, wlen φ b ≤ F.R (rank (τ.dart i).src) ∧
    τ.st i = F.origin n x (τ.dart i).src * b
  /-- points of a slot follow one of the two halves -/
  global : ∀ i < τ.N, ∀ k, ∃ s : Bool, ∃ m ≤ n, ∃ b,
    wlen φ b ≤ F.R (max (rank (τ.dart i).1) (rank (τ.dart i).1.tail)) ∧
    τ.pt i k = F.half n x ((τ.dart i).1, s) m b
  /-- near a vertex the spacer bound depends on this vertex only -/
  near : ∀ i < τ.N, ∀ k, ∀ s : Bool,
    wlen φ ((F.origin n x (Port.vtx ((τ.dart i).1, s)))⁻¹ * τ.pt i k) ≤ t →
    ∃ m ≤ n, ∃ b, wlen φ b ≤ F.R (rank (Port.vtx ((τ.dart i).1, s))) ∧
      τ.pt i k = F.half n x ((τ.dart i).1, s) m b
  /-- slots that end in different connections at `v` are separated near `v` -/
  apart : ∀ i < τ.N, ∀ i' < τ.N, i ≠ i' → ∀ v,
    ((τ.dart i).src = v ∨ (τ.dart i).tgt = v) → ((τ.dart i').src = v ∨ (τ.dart i').tgt = v) →
    ¬ τ.Follows v i i' → ¬ τ.Follows v i' i → ∀ k k',
    wlen φ ((F.origin n x v)⁻¹ * τ.pt i k) ≤ t → wlen φ ((F.origin n x v)⁻¹ * τ.pt i' k') ≤ t →
    F.T (rank v) < wlen φ ((τ.pt i k)⁻¹ * τ.pt i' k')
  /-- the two slots of one edge are separated, except at an edge that ends in a leaf -/
  thick : ∀ i < τ.N, ∀ i' < τ.N, i ≠ i' → (τ.dart i).1 = (τ.dart i').1 →
    (τ.dart i).1.length ≠ H → ∀ k k',
    F.T (min (rank (τ.dart i).1) (rank (τ.dart i).1.tail)) < wlen φ ((τ.pt i k)⁻¹ * τ.pt i' k')

end Tour

/-- What the geometry supplies: families, and good tours for all choices of words at all large
scales, for every height, every exponent and every ranking of the vertices. -/
def HasTours (φ : A → G) : Prop :=
  ∀ (H P : ℕ) (rank : Vtx → ℕ), Function.Injective rank →
    ∃ F : Families φ H P rank, ∀ t, ∃ n₀, ∀ n ∈ F.scales, n₀ ≤ n →
      ∀ x : Port → Fin (n ^ P), ∃ τ : Tour F n x, τ.Good t

/-- The statement of Theorem 3.1 of the paper. -/
def TreeArgument : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ → HasTours φ →
    ¬ IsET0L (wordProblem φ)

end Et0l
