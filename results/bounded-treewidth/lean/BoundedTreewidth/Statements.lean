import BoundedTreewidth.Pieces
import BoundedTreewidth.Decode

/-!
# Statements

The statements of the main steps, as definitions of type `Prop`. Each of them is proved in another
file for the class of graphs of tree-width at most `t`:

* `WidthClassExists`, `LinearCliques`, `BalancedBag` in `Facts`, `ExpCount` in `Count`,
* `OrbitMoment` in `Moment`, `FewOrbits` in `Few`, `CutUnlabelled` in `CutUnl`,
  `Bootstrap` in `Bootstrap`, `BlocksBeyond` in `Beyond`,
* `SubcriticalLabelled` in `Labelled`, without any hypothesis,
* `MainLabelled` in `MainLab`, from Theorem 8 of Drmota, Fusy, Kang, Kraus and Rué,
* `MainUnlabelled` in `Main`, from Theorem 13 of the same paper.

The names in brackets are the numbers in `paper.tex`. A statement that mentions a class `𝒢` or a
number `r` is needed only for the class of graphs of tree-width at most `t` and for the radius of
convergence `r` of its rooted connected graphs. Some of them fail for other classes, for example for
the class of all graphs.
-/

namespace BTW

open scoped ENNReal
open Filter Topology

/-! ### The class of graphs of tree-width at most `t` -/

/-- [Section 2] Tree-width at most `t` is closed under subgraphs and attaching. -/
def WidthClassExists (t : ℕ) : Prop :=
  ∃ 𝒢 : GClass, ∀ (V : Type) [Finite V] (G : SimpleGraph V), 𝒢.mem G ↔ WidthLE G t

/-- [Lemma 3(a)] Exponentially many isomorphism classes. -/
def ExpCount (𝒢 : GClass) : Prop :=
  ∃ L : ℕ, ∀ n, Finite (GCl 𝒢 n) ∧ Nat.card (GCl 𝒢 n) ≤ L ^ n

/-- [Lemma 3(b)] Linearly many ordered cliques, given as injective maps with adjacent images. -/
def LinearCliques (t : ℕ) : Prop :=
  ∃ L : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), WidthLE G t → ∀ s, 1 ≤ s →
    Nat.card {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)} ≤ L * Fintype.card V

/-- [Lemma 3(c)] A balanced bag. The conclusion also says that the bag can be completed to a
clique without increasing the width, which is what the cut needs. -/
def BalancedBag (t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), WidthLE G t → ∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) →
    ∃ S : Finset V, S.card ≤ t + 1 ∧
      WidthLE (G ⊔ SimpleGraph.fromRel fun u v => u ∈ S ∧ v ∈ S) t ∧
      ∀ A : Finset V, (∀ a ∈ A, a ∉ S) → (G.induce (A : Set V)).Preconnected →
        ∑ a ∈ A, μ a ≤ (∑ v, μ v) / 2

/-! ### Decorated blocks -/

/-- Isomorphism classes of decorated blocks with `k` vertices. -/
def Blk (𝒢 : GClass) (k : ℕ) : Type := {c : PCl 𝒢 k 0 // c.Real}

/-- The number of orbits of the automorphism group of a piece on its interior. -/
noncomputable def Piece.orbits {C U τ : Type} (p : Piece C U τ) : ℕ :=
  Nat.card (Quot fun u v : U => ∃ i : Piece.Iso p p, i.e u = v)

noncomputable def Blk.orbits {𝒢 : GClass} {k : ℕ} (c : Blk 𝒢 k) : ℕ := (Quotient.out c.1).orbits

noncomputable def blkWeight (𝒢 : GClass) (r : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := ∑' c : Blk 𝒢 k, c.1.wt r

/-- [Lemma 5(b), (4.1)] Second moment of the number of orbits, at every `r` where the rooted graphs
have finite total weight. -/
def OrbitMoment (𝒢 : GClass) (r : ℝ≥0∞) : Prop :=
  ∑' c : Col 𝒢, r ^ c.size ≠ ⊤ →
    ∑' k, ∑' c : Blk 𝒢 k, ((c.orbits * (c.orbits - 1) : ℕ) : ℝ≥0∞) * c.1.wt r
      ≤ ∑' c : Col 𝒢, r ^ c.size

/-! ### Section 5 and Appendix A: few orbits -/

/-- [Proposition 6] Blocks with few orbits have exponentially small weight. -/
def FewOrbits (𝒢 : GClass) (r : ℝ≥0∞) : Prop :=
  ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : ℕ,
    ∑' c : {c : Blk 𝒢 k // (c.orbits : ℝ) ≤ δ * k}, c.1.1.wt r
      ≤ C * ENNReal.ofReal (Real.exp (-η * k))

/-! ### The cut -/

/-- [(2.3)] The quadratic inequality for `u k = k ^ 2 * b k`. -/
def Quadratic (t : ℕ) (u : ℕ → ℝ≥0∞) : Prop :=
  ∃ (L : ℝ≥0∞) (k₀ : ℕ), L ≠ ⊤ ∧ ∀ k, k₀ ≤ k →
    u k ≤ L * ∑ s ∈ Finset.Icc 2 (t + 1),
      ∑ i ∈ (Finset.range k).filter fun i => k ≤ 4 * i ∧ k ≤ 4 * (k + s - i) ∧ k + s - i < k,
        u i * u (k + s - i)

/-- [Lemma 4, unlabelled] The cut at a balanced bag. -/
def CutUnlabelled (t : ℕ) (𝒢 : GClass) (r : ℝ≥0∞) : Prop :=
  Quadratic t fun k => (k : ℝ≥0∞) ^ 2 * blkWeight 𝒢 r k

/-- [Lemma 4, end of proof] A summable solution decays exponentially. -/
def Bootstrap (t : ℕ) : Prop :=
  ∀ u : ℕ → ℝ≥0∞, ∑' k, u k ≠ ⊤ → Quadratic t u →
    ∃ z : ℝ≥0∞, 1 < z ∧ ∑' k, u k * z ^ k ≠ ⊤

/-- [Section 6, (6.1)] The conclusion of Sections 2 to 5: the blocks converge beyond the critical
point `r`, the radius of convergence for the rooted graphs. -/
def BlocksBeyond (𝒢 : GClass) (r : ℝ≥0∞) : Prop :=
  ∃ z : ℝ≥0∞, 1 < z ∧ ∑' k, blkWeight 𝒢 r k * z ^ k ≠ ⊤

/-! ### The main theorems -/

/-- The number of labelled graphs on `n` vertices with tree-width at most `t`. -/
noncomputable def labelledCount (t n : ℕ) : ℕ := Nat.card {G : SimpleGraph (Fin n) // WidthLE G t}

/-- The number of isomorphism classes of graphs on `n` vertices with tree-width at most `t`. -/
noncomputable def unlabelledCount (t n : ℕ) : ℕ :=
  Nat.card (Quotient (Setoid.mk
    (fun G H : {G : SimpleGraph (Fin n) // WidthLE G t} => Nonempty (G.1 ≃g H.1))
    ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩))

/-- [Theorem 2] The labelled class is subcritical: the generating function of the rooted connected
graphs has a radius of convergence `ρ` and a finite value `τ` there, and that of the blocks
converges at some `z τ` with `z > 1`. -/
def SubcriticalLabelled (t : ℕ) : Prop :=
  let c : ℕ → ℕ := fun n => n * Nat.card {G : SimpleGraph (Fin n) // WidthLE G t ∧ G.Connected}
  let β : ℕ → ℕ := fun k => Nat.card {K : SimpleGraph (Fin k) // WidthLE K t ∧ IsBlock K}
  ∃ ρ τ z : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧ τ ≠ ⊤ ∧ 1 < z ∧
    ∑' n, c n * ρ ^ n / n.factorial = τ ∧
    (∀ x, ρ < x → ∑' n, c n * x ^ n / n.factorial = ⊤) ∧
    ∑' k, β k * (z * τ) ^ k / k.factorial ≠ ⊤

/-- The number of isomorphism classes of connected graphs on `n` vertices with tree-width at most
`t`. -/
noncomputable def unlabelledConnectedCount (t n : ℕ) : ℕ :=
  Nat.card (Quotient (Setoid.mk
    (fun G H : {G : SimpleGraph (Fin n) // WidthLE G t ∧ G.Connected} => Nonempty (G.1 ≃g H.1))
    ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩))

/-- [Theorem 1] Part (a) for all graphs and part (b) for connected graphs, with the same `ρ`. -/
def MainUnlabelled : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ ρ : ℝ, 1 < ρ ∧
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (unlabelledCount t n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * ρ ^ n)) atTop (𝓝 c)) ∧
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (unlabelledConnectedCount t n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * ρ ^ n)) atTop (𝓝 c)

/-- [Theorem 2, the count] -/
def MainLabelled : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
    Tendsto (fun n : ℕ => (labelledCount t n : ℝ) /
      ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n * n.factorial)) atTop (𝓝 c)

end BTW
