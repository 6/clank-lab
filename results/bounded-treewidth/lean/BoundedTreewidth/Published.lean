import BoundedTreewidth.Basic

/-!
# The published input

M. Drmota, É. Fusy, M. Kang, V. Kraus and J. Rué, *Asymptotic study of subcritical graph classes*,
SIAM J. Discrete Math. 25 (2011), 1615–1651, arXiv:1003.4699. This file states Theorem 8 (labelled)
and Theorem 13 (unlabelled) of that paper, for all block-stable classes, with the definitions they
use. They are propositions, `DFKKRTheorem8` and `DFKKRTheorem13`. They are not proved here, and
they occur as explicit hypotheses of the two final theorems and nowhere else.

All power series have nonnegative coefficients and are given by their values in `[0, ∞]`. The radius
of convergence is the supremum of the points with finite value.
-/

namespace BTW

namespace Published

open scoped ENNReal
open Filter Topology

/-- A class of graphs. -/
abbrev GraphClass : Type 1 := ∀ V : Type, SimpleGraph V → Prop

/-- A block of `G`: a maximal set of vertices that induces a 2-connected graph (or an edge). -/
def IsBlockOf {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  Maximal (fun S : Set V => IsBlock (G.induce S)) S

/-- [Section 2.2] "A graph class `G` is called block-stable if it contains the link-graph `ℓ`, which
is a graph with one edge together with its two (labelled) end vertices, and satisfies the property
that a graph `G` belongs to `G` if and only if all the blocks of `G` belong to `G`." Classes of
graphs are closed under relabelling. -/
structure BlockStable (𝒢 : GraphClass) : Prop where
  iso : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, Nonempty (G ≃g H) → 𝒢 V G → 𝒢 W H
  link : 𝒢 (Fin 2) ⊤
  blocks : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    𝒢 V G ↔ ∀ S : Set V, IsBlockOf G S → 𝒢 S (G.induce S)

/-! ### Labelled classes -/

/-- The number of graphs of the class with vertex set `Fin n`. -/
noncomputable def lab (𝒢 : GraphClass) (n : ℕ) : ℕ := Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G}

/-- The number of connected graphs of the class with vertex set `Fin n`. -/
noncomputable def labConn (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ G.Connected}

/-- The number of 2-connected graphs of the class with vertex set `Fin n`. -/
noncomputable def labBlock (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ IsBlock G}

/-- `C•(z)`, the exponential generating function of the rooted connected graphs. -/
noncomputable def CEgf (𝒢 : GraphClass) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ((n * labConn 𝒢 n : ℕ) : ℝ≥0∞) * z ^ n / n.factorial

/-- `B'(y)`, the derivative of the exponential generating function of the 2-connected graphs. -/
noncomputable def BEgf' (𝒢 : GraphClass) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (labBlock 𝒢 (n + 1) : ℝ≥0∞) * y ^ n / n.factorial

/-- The radius of convergence. -/
noncomputable def radius (f : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ := sSup {x | f x ≠ ⊤}

/-- [Definition 5] The labelled class is subcritical: `C•(ρ) < η`, where `ρ` and `η` are the radii
of convergence of `C•` and `B'`. -/
def LabelledSubcritical (𝒢 : GraphClass) : Prop := CEgf 𝒢 (radius (CEgf 𝒢)) < radius (BEgf' 𝒢)

/-- [Theorem 8] "Let `G` be a subcritical block-stable graph class with the property that
`[z^n] C•(z) > 0` for `n ≥ n₀`. Then there exist constants `γ ≥ e ≈ 2.71828` and `c > 0` such that
`[z^n] G(z) = c n^{-5/2} γ^n (1 + o(1))` as `n → ∞`." Here `G(z)` is the exponential generating
function. -/
def DFKKRTheorem8 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → LabelledSubcritical 𝒢 → (∃ n₀, ∀ n, n₀ ≤ n → 0 < labConn 𝒢 n) →
    ∃ c γ : ℝ, 0 < c ∧ Real.exp 1 ≤ γ ∧
      Tendsto (fun n : ℕ => (lab 𝒢 n / n.factorial : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop
        (𝓝 c)

/-! ### Unlabelled classes -/

/-- The number of graphs of the class with `n` vertices, up to isomorphism. -/
noncomputable def unl (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card (Quotient (Setoid.mk
    (fun G H : {G : SimpleGraph (Fin n) // 𝒢 _ G} => Nonempty (G.1 ≃g H.1))
    ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩))

/-- Rooted connected graphs with vertex set `Fin n`. -/
abbrev Rooted (𝒢 : GraphClass) (n : ℕ) : Type :=
  {p : SimpleGraph (Fin n) × Fin n // 𝒢 _ p.1 ∧ p.1.Connected}

/-- Isomorphisms of rooted graphs preserve the root. -/
instance rootedSetoid (𝒢 : GraphClass) (n : ℕ) : Setoid (Rooted 𝒢 n) where
  r p q := ∃ φ : p.1.1 ≃g q.1.1, φ p.1.2 = q.1.2
  iseqv :=
    { refl := fun _ => ⟨.refl, rfl⟩
      symm := fun ⟨φ, h⟩ => ⟨φ.symm, by rw [← h]; exact φ.symm_apply_apply _⟩
      trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, by change ψ (φ _) = _; rw [h, h']⟩ }

/-- The number of rooted connected graphs of the class with `n` vertices, up to isomorphism. -/
noncomputable def unlRooted (𝒢 : GraphClass) (n : ℕ) : ℕ := Nat.card (Quotient (rootedSetoid 𝒢 n))

/-- (12) `f(z)`, the ordinary generating function of the unlabelled rooted connected graphs. -/
noncomputable def f (𝒢 : GraphClass) (z : ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, (unlRooted 𝒢 n : ℝ≥0∞) * z ^ n

/-- The weight monomial of a permutation: the product of `s j` over its cycles, where `j` is the
length of the cycle. Fixed points are cycles of length 1. -/
noncomputable def cyc {V : Type} (σ : Equiv.Perm V) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∏ᶠ o : Quotient (Equiv.Perm.SameCycle.setoid σ), s (Nat.card {v : V // Quotient.mk _ v = o})

/-- `σ` is an automorphism of `G`. -/
def Fixes {V : Type} (σ : Equiv.Perm V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y

/-- The cycle index sum of the connected graphs of the class. -/
noncomputable def ZC (𝒢 : GraphClass) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∑' p : {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
      𝒢 _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2}, cyc p.1.1 s

/-- The cycle index sum of the derived 2-connected graphs of the class. The distinguished vertex
`none` has no label and is preserved by the permutations. -/
noncomputable def ZB' (𝒢 : GraphClass) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∑' p : {p : Equiv.Perm (Fin n) × SimpleGraph (Option (Fin n)) //
      𝒢 _ p.2 ∧ IsBlock p.2 ∧ Fixes (Equiv.optionCongr p.1) p.2}, cyc p.1.1 s

/-- (13) `g(y, z) = Z_{B'}(y, f(z²), f(z³), …)`. -/
noncomputable def g (𝒢 : GraphClass) (y z : ℝ≥0∞) : ℝ≥0∞ :=
  ZB' 𝒢 fun j => if j = 1 then y else f 𝒢 (z ^ j)

/-- (14) `A(z) = ∑_{i ≥ 2} (1/i) Z_{B'}(f(z^i), f(z^{2i}), …)`. -/
noncomputable def A (𝒢 : GraphClass) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i : ℕ, if 2 ≤ i then (i : ℝ≥0∞)⁻¹ * ZB' 𝒢 (fun j => f 𝒢 (z ^ (i * j))) else 0

/-- `q(z) = Z_C(0, z², z³, …)`. -/
noncomputable def q (𝒢 : GraphClass) (z : ℝ≥0∞) : ℝ≥0∞ := ZC 𝒢 fun j => if j = 1 then 0 else z ^ j

/-- [Definition 10] The unlabelled class is subcritical. The conditions are (i) `ρ ≠ 0`, (ii) `g` is
analytic at `(f(ρ), ρ)`, (iii) the radius of convergence of `A` is larger than `ρ`, and (b) that of
`q` is larger than `ρ`. For (ii) we ask that the series `g` converges at a point that is larger in
both coordinates, so that `(f(ρ), ρ)` is inside its domain of convergence. -/
structure UnlabelledSubcritical (𝒢 : GraphClass) : Prop where
  i : radius (f 𝒢) ≠ 0
  ii : ∃ y z, f 𝒢 (radius (f 𝒢)) < y ∧ radius (f 𝒢) < z ∧ g 𝒢 y z ≠ ⊤
  iii : radius (f 𝒢) < radius (A 𝒢)
  b : radius (f 𝒢) < radius (q 𝒢)

/-- [Theorem 13] "Let `G` be an unlabelled subcritical block-stable graph class such that
`[z^n] C•(z) > 0` for `n ≥ n₀`. Then there exist constants `c > 0` and `γ` such that
`[z^n] G(z) = c n^{-5/2} γ^n (1 + o(1))` as `n → ∞` for `γ ≥ γ* ≈ 2.95576`, where `γ*` is the growth
rate of unlabelled forests." We use only `γ > 1`. -/
def DFKKRTheorem13 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → UnlabelledSubcritical 𝒢 →
    (∃ n₀, ∀ n, n₀ ≤ n → 0 < unlRooted 𝒢 n) →
    ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
      Tendsto (fun n : ℕ => (unl 𝒢 n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop (𝓝 c)

end Published

end BTW
