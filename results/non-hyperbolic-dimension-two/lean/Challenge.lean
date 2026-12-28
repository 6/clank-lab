import CdTwo

/-!
# A finitely presented non-hyperbolic group of cohomological dimension two without
Baumslag–Solitar subgroups

This file displays the main theorem, the definitions in its conclusion, the two groups in the
propositions, and the four published theorems that are hypotheses. It also checks the axioms of the
main theorem and of each lemma and proposition of the paper.
-/

open Finset
namespace CdTwo

/-! ### The main theorem -/

example (I1 : CAT0Input) (I2 : FlatInput) (I3 : HypInput) (I4 : ExtInput) :
    ∃ (G : Type) (_ : Group G),
      -- finitely presented
      Group.IsFinitelyPresented G ∧
      -- of integral cohomological dimension two
      (∃ r₂ r₁ r₀, FinRes G r₂ r₁ r₀) ∧ ¬ CdLeOne G ∧
      -- without Baumslag–Solitar subgroups
      (∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ¬ ∃ f : BS p q →* G, Function.Injective f) ∧
      -- not hyperbolic
      ¬ HypGroup G ∧
      -- a subgroup of a hyperbolic group
      ∃ (H : Type) (_ : Group H) (j : G →* H), HypGroup H ∧ Function.Injective j :=
  main I1 I2 I3 I4

/-! ### Definitions in the conclusion -/

/-- `BS(p, q)` has generators `x`, `t` and the relation `t x ^ p t⁻¹ = x ^ q`. -/
example (p q : ℤ) : BS p q = PresentedGroup
    ({FreeGroup.of true * FreeGroup.of false ^ p * (FreeGroup.of true)⁻¹ *
      (FreeGroup.of false ^ q)⁻¹} : Set (FreeGroup Bool)) := rfl

/-- Gromov's four-point condition for the graph metric. -/
example {V : Type} (Δ : SimpleGraph V) : Hyp Δ ↔ ∃ δ : ℕ, ∀ w x y z,
    Δ.dist w x + Δ.dist y z ≤
      max (Δ.dist w y + Δ.dist x z) (Δ.dist w z + Δ.dist x y) + δ := Iff.rfl

/-- A hyperbolic group acts geometrically on a hyperbolic graph. By the Švarc–Milnor lemma this is
equivalent to the definition by Cayley graphs; the equivalence is not proved here. -/
example (G : Type) [Group G] : HypGroup G ↔
    ∃ (V : Type) (Δ : SimpleGraph V) (_ : MulAction G V), Δ.Connected ∧
      (∀ v, (Δ.neighborSet v).Finite) ∧ (∀ (g : G) (v w : V), Δ.Adj v w → Δ.Adj (g • v) (g • w)) ∧
      (∀ v : V, (MulAction.stabilizer G v : Set G).Finite) ∧
      Finite (Quotient (MulAction.orbitRel G V)) ∧ Hyp Δ := Iff.rfl

/-- An exact sequence `0 → ℤ[G]^r₂ → ℤ[G]^r₁ → ℤ[G]^r₀ → ℤ → 0`. -/
example (G : Type) [Group G] (r₂ r₁ r₀ : ℕ) : FinRes G r₂ r₁ r₀ ↔
    ∃ (d₂ : (Fin r₂ → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin r₁ → MonoidAlgebra ℤ G))
      (d₁ : (Fin r₁ → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin r₀ → MonoidAlgebra ℤ G))
      (e : (Fin r₀ → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] Triv G),
      Function.Injective d₂ ∧ Function.Exact d₂ d₁ ∧ Function.Exact d₁ e ∧
        Function.Surjective e := Iff.rfl

/-- The trivial module `ℤ`: a group element acts as the identity. -/
example (G : Type) [Group G] (g : G) (z : Triv G) : MonoidAlgebra.single g (1 : ℤ) • z = z := by
  rw [triv_smul, aug_single]; exact one_mul (show ℤ from z)

/-- An exact sequence `0 → P₁ → P₀ → ℤ → 0` with projective modules. -/
example (G : Type) [Group G] : CdLeOne G ↔
    ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module (MonoidAlgebra ℤ G) P₁)
      (_ : AddCommGroup P₀) (_ : Module (MonoidAlgebra ℤ G) P₀)
      (i : P₁ →ₗ[MonoidAlgebra ℤ G] P₀) (p : P₀ →ₗ[MonoidAlgebra ℤ G] Triv G),
      Module.Projective (MonoidAlgebra ℤ G) P₁ ∧ Module.Projective (MonoidAlgebra ℤ G) P₀ ∧
        Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := Iff.rfl

/-! ### The two groups in the propositions -/

/-- `loops X b` consists of the classes of edge loops at `b`, where the two ways round a square are
equal. -/
example {ι : Type} [LinearOrder ι] (X : Cx ι) (b : X.Cube) (g : Words X) :
    g ∈ loops X b ↔ ∃ w, Reach X b b w ∧ PresentedGroup.mk _ w = g := Iff.rfl

/-- `levelLoops X b` consists of the loops of signed length zero. -/
example {ι : Type} [LinearOrder ι] (X : Cx ι) (b : X.Cube) (g : Words X) :
    g ∈ levelLoops X b ↔ g ∈ loops X b ∧ height X g = 1 := Iff.rfl

/-- A deck transformation is a permutation of the cubes that keeps faces and lies over the
identity. -/
example {ι : Type} [LinearOrder ι] {Y X : Cx ι} (p : Y.Cover X) (f : Equiv.Perm Y.Cube) :
    f ∈ Deck p ↔ (∀ y, p.f (f y) = p.f y) ∧ ∀ ε i y, i ∈ Y.col y → f (Y.d ε i y) = Y.d ε i (f y) :=
  Iff.rfl

/-! ### The four published theorems -/

/-- A nonempty, connected, simply connected cube complex of dimension at most three with flag links
is CAT(0), and so has the homology of a point. -/
example : CAT0Input ↔ ∀ Y : CubeCx (Fin 3), (∃ v, Y.col v = ∅) → Y.Conn Set.univ →
    Y.LoopFree Set.univ → Flag Y.cx → Y.Acyclic := Iff.rfl

/-- Such a complex is hyperbolic if its flat rectangles are uniformly thin. -/
example : FlatInput ↔ ∀ Y : CubeCx (Fin 3), IsCAT0 Y →
    (∃ L : ℕ, ∀ a b f, 1 ≤ a → 1 ≤ b → Y.FlatRect a b f → min a b ≤ L) → Hyp Y.vg := Iff.rfl

/-- A torsion-free hyperbolic group contains no `ℤ²`, and if two powers of a nontrivial element are
conjugate then their exponents have equal absolute values. -/
example : HypInput ↔ ∀ (G : Type) [Group G], HypGroup G → (∀ x : G, IsOfFinOrder x → x = 1) →
    (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) ∧
      ∀ (x t : G) (m n : ℤ), x ≠ 1 → t * x ^ m * t⁻¹ = x ^ n → |m| = |n| := Iff.rfl

/-- If `G` is hyperbolic and some extension `G ⋊ ℤ` contains no `ℤ²`, then `G` has a characteristic
finite-index subgroup that is a free product of closed surface groups and free groups. -/
example : ExtInput ↔ ∀ (G : Type) [Group G] (θ : Multiplicative ℤ →* MulAut G), HypGroup G →
    ¬ HasZ2 (G ⋊[θ] Multiplicative ℤ) →
    ∃ K : Subgroup G, K.Characteristic ∧ K.FiniteIndex ∧
      ∃ (I : Type) (A : I → Type) (_ : ∀ i, Group (A i)),
        (∀ i, IsSurf (A i) ∨ IsFree (A i)) ∧ Nonempty (K ≃* Monoid.CoprodI A) := Iff.rfl

/-! ### Small tests -/

/-- `BS(1, 1)` contains `ℤ²`. -/
example : HasZ2 (BS 1 1) := Paper.bs_b one_ne_zero one_ne_zero rfl

/-- The trivial group is hyperbolic. -/
example : HypGroup Unit := by
  refine ⟨Unit, ⊥, inferInstance, ?_, fun _ => Set.toFinite _, fun _ _ _ h => h.elim,
    fun _ => Set.toFinite _, inferInstance, 0, fun w x y z => by simp⟩
  exact ⟨fun _ _ => .refl _⟩

/-- The count at the value of `n` in the main theorem. -/
example : num (X (2 ^ 65 + 1)) 0 + 2 * num (X (2 ^ 65 + 1)) 2 <
    num (X (2 ^ 65 + 1)) 1 + 3 * num (X (2 ^ 65 + 1)) 3 :=
  Paper.count ⟨2 ^ 64, by norm_num⟩ (by norm_num)

/-! ### Axioms -/

/-- info: 'CdTwo.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main

/-- info: 'CdTwo.Paper.labels_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.labels_a

/-- info: 'CdTwo.Paper.labels_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Paper.labels_b

/-- info: 'CdTwo.Paper.labels_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.labels_c

/-- info: 'CdTwo.Paper.links_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.links_a

/-- info: 'CdTwo.Paper.links_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.links_b

/-- info: 'CdTwo.Paper.rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.rectangles

/-- info: 'CdTwo.Paper.morse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.morse

/-- info: 'CdTwo.Paper.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.count

/-- info: 'CdTwo.Paper.deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.deck

/-- info: 'CdTwo.Paper.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.level

/-- info: 'CdTwo.Paper.group_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.group_a

/-- info: 'CdTwo.Paper.group_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.group_b

/-- info: 'CdTwo.Paper.group_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.group_c

/-- info: 'CdTwo.Paper.group_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.group_d

/-- info: 'CdTwo.Paper.ranks_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.ranks_a

/-- info: 'CdTwo.Paper.ranks_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.ranks_b

/-- info: 'CdTwo.Paper.bs_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.bs_a

/-- info: 'CdTwo.Paper.bs_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paper.bs_b

end CdTwo
