import BoundedTreewidth

/-!
# The main results of the paper

This file can be read on its own against `paper.tex`. It writes out every definition that Mathlib
lacks. The proofs at the end only refer to the package.

The counts use Theorems 8 and 13 of M. Drmota, É. Fusy, M. Kang, V. Kraus and J. Rué, *Asymptotic
study of subcritical graph classes*, SIAM J. Discrete Math. 25 (2011), 1615–1651, arXiv:1003.4699.
The scaling limit uses Theorem 5.1 of K. Panagiotou, B. Stufler and K. Weller, *Scaling limits of
random graphs from subcritical classes*, Ann. Probab. 44 (2016), 3291–3334, arXiv:1411.1865. They are
stated here as `Theorem8`, `Theorem13` and `Theorem51`, for all block-stable classes, and are
hypotheses of the results that use them.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Challenge

/-- `G` has a tree decomposition whose bags have at most `t + 1` vertices. -/
def WidthLE {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset V),
    T.IsTree ∧
    (∀ v, ∃ i, v ∈ bag i) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Preconnected) ∧
    (∀ i, (bag i).card ≤ t + 1)

/-- A class of graphs. -/
abbrev GraphClass : Type 1 := ∀ V : Type, SimpleGraph V → Prop

/-- The graphs of tree-width at most `t`. -/
def width (t : ℕ) : GraphClass := fun _ G => WidthLE G t

/-- The connected graphs of a class. -/
def conn (𝒢 : GraphClass) : GraphClass := fun V G => 𝒢 V G ∧ G.Connected

/-- Two graphs of the class with vertex set `Fin n` are equivalent if they are isomorphic. -/
def iso (𝒢 : GraphClass) (n : ℕ) : Setoid {G : SimpleGraph (Fin n) // 𝒢 _ G} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- The number of graphs of the class with `n` vertices, up to isomorphism. -/
noncomputable def unlabelled (𝒢 : GraphClass) (n : ℕ) : ℕ := Nat.card (Quotient (iso 𝒢 n))

/-- The number of graphs of the class with vertex set `Fin n`. -/
noncomputable def labelled (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G}

/-! ### Blocks and block-stable classes -/

/-- 2-connected, or a single edge: at least two vertices, connected, and no cut vertex. -/
def IsBlock {V : Type} (K : SimpleGraph V) : Prop :=
  Nontrivial V ∧ K.Connected ∧ ∀ w : V, (K.induce {w}ᶜ).Preconnected

/-- A block of `G` is a maximal vertex set that induces such a graph. -/
def IsBlockOf {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  Maximal (fun S : Set V => IsBlock (G.induce S)) S

/-- The class is closed under isomorphism, contains the single edge, and contains a finite graph
exactly when it contains all its blocks. -/
def BlockStable (𝒢 : GraphClass) : Prop :=
  (∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W), Nonempty (G ≃g H) → 𝒢 V G → 𝒢 W H) ∧
  𝒢 (Fin 2) ⊤ ∧
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 𝒢 V G ↔ ∀ S, IsBlockOf G S → 𝒢 S (G.induce S)

/-! ### Labelled classes

Power series have nonnegative coefficients and are given by their values in `[0, ∞]`. -/

/-- The radius of convergence. -/
noncomputable def radius (f : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ := sSup {x | f x ≠ ⊤}

/-- The number of connected graphs of the class with vertex set `Fin n`. -/
noncomputable def connected (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ G.Connected}

/-- The number of blocks of the class with vertex set `Fin n`. -/
noncomputable def blocks (𝒢 : GraphClass) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ IsBlock G}

/-- `C•(x) = x C'(x)`, for the exponential generating function `C` of the connected graphs. -/
noncomputable def C (𝒢 : GraphClass) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ((n * connected 𝒢 n : ℕ) : ℝ≥0∞) * x ^ n / n.factorial

/-- `B'(y)`, for the exponential generating function `B` of the blocks. -/
noncomputable def B' (𝒢 : GraphClass) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (blocks 𝒢 (n + 1) : ℝ≥0∞) * y ^ n / n.factorial

/-- `C•(ρ) < ρ_B`, where `ρ` and `ρ_B` are the radii of convergence of `C•` and `B'`. -/
def LabelledSubcritical (𝒢 : GraphClass) : Prop := C 𝒢 (radius (C 𝒢)) < radius (B' 𝒢)

/-- Theorem 8 of the published paper. -/
def Theorem8 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → LabelledSubcritical 𝒢 → (∃ n₀, ∀ n, n₀ ≤ n → 0 < connected 𝒢 n) →
    ∃ c γ : ℝ, 0 < c ∧ Real.exp 1 ≤ γ ∧
      Tendsto (fun n : ℕ => (labelled 𝒢 n / n.factorial : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n))
        atTop (𝓝 c)

/-! ### Unlabelled classes -/

/-- Rooted connected graphs of the class with vertex set `Fin n`, up to isomorphisms that preserve
the root. -/
def rootedIso (𝒢 : GraphClass) (n : ℕ) :
    Setoid {p : SimpleGraph (Fin n) × Fin n // 𝒢 _ p.1 ∧ p.1.Connected} where
  r p q := ∃ φ : p.1.1 ≃g q.1.1, φ p.1.2 = q.1.2
  iseqv :=
    ⟨fun _ => ⟨.refl, rfl⟩, fun ⟨φ, h⟩ => ⟨φ.symm, by rw [← h]; exact φ.symm_apply_apply _⟩,
      fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, by change ψ (φ _) = _; rw [h, h']⟩⟩

/-- The number of rooted connected graphs of the class with `n` vertices, up to isomorphism. -/
noncomputable def rooted (𝒢 : GraphClass) (n : ℕ) : ℕ := Nat.card (Quotient (rootedIso 𝒢 n))

/-- `R(x)`, the ordinary generating function of the rooted connected graphs up to isomorphism. -/
noncomputable def R (𝒢 : GraphClass) (x : ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, (rooted 𝒢 n : ℝ≥0∞) * x ^ n

/-- The product of `s j` over the cycles of `σ`, where `j` is the length of the cycle. -/
noncomputable def cycles {V : Type} (σ : Equiv.Perm V) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∏ᶠ o : Quotient (Equiv.Perm.SameCycle.setoid σ), s (Nat.card {v : V // Quotient.mk _ v = o})

/-- `σ` is an automorphism of `G`. -/
def Fixes {V : Type} (σ : Equiv.Perm V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y

/-- `Z_C`, the cycle index sum of the connected graphs. -/
noncomputable def ZC (𝒢 : GraphClass) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∑' p : {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
      𝒢 _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2}, cycles p.1.1 s

/-- `Z_{B'}`, the cycle index sum of the blocks with a distinguished vertex `none`, which has no
label and is fixed. -/
noncomputable def ZB' (𝒢 : GraphClass) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∑' p : {p : Equiv.Perm (Fin n) × SimpleGraph (Option (Fin n)) //
      𝒢 _ p.2 ∧ IsBlock p.2 ∧ Fixes (Equiv.optionCongr p.1) p.2}, cycles p.1.1 s

/-- `Z_{B'}(y, R(x²), R(x³), …)`. -/
noncomputable def g (𝒢 : GraphClass) (y x : ℝ≥0∞) : ℝ≥0∞ :=
  ZB' 𝒢 fun j => if j = 1 then y else R 𝒢 (x ^ j)

/-- `A(x) = ∑_{i ≥ 2} Z_{B'}(R(x^i), R(x^{2i}), …) / i`. -/
noncomputable def A (𝒢 : GraphClass) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i : ℕ, if 2 ≤ i then (i : ℝ≥0∞)⁻¹ * ZB' 𝒢 (fun j => R 𝒢 (x ^ (i * j))) else 0

/-- Definition 10 of the published paper. With `r` the radius of convergence of `R`: `r ≠ 0`, the
series `g` converges beyond `(R(r), r)` in both coordinates, and `A` and `Z_C(0, x², x³, …)` have
radii of convergence larger than `r`. -/
def UnlabelledSubcritical (𝒢 : GraphClass) : Prop :=
  radius (R 𝒢) ≠ 0 ∧
  (∃ y x, R 𝒢 (radius (R 𝒢)) < y ∧ radius (R 𝒢) < x ∧ g 𝒢 y x ≠ ⊤) ∧
  radius (R 𝒢) < radius (A 𝒢) ∧
  radius (R 𝒢) < radius fun x => ZC 𝒢 fun j => if j = 1 then 0 else x ^ j

/-- Theorem 13 of the published paper. It has `γ ≥ 2.95…`. Only `γ > 1` is used. -/
def Theorem13 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → UnlabelledSubcritical 𝒢 → (∃ n₀, ∀ n, n₀ ≤ n → 0 < rooted 𝒢 n) →
    ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
      Tendsto (fun n : ℕ => (unlabelled 𝒢 n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop (𝓝 c)

/-! ### The scaling limit -/

/-- The vertices of a connected graph with `c` times the graph distance, where `c > 0`. -/
@[reducible] noncomputable def graphMetric {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {c : ℝ} (hc : 0 < c) : MetricSpace (Fin n) where
  dist u v := c * G.dist u v
  dist_self u := by simp
  dist_comm u v := by rw [G.dist_comm]
  dist_triangle u v w := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG.dist_triangle) hc.le
  eq_of_dist_eq_zero h := by
    simpa [hc.ne', hG.dist_eq_zero_iff] using h

open Classical in
/-- The graph `G` with `c` times the graph distance, as a point of the space of compact metric
spaces up to isometry with the Gromov–Hausdorff distance. It has this meaning if `G` is connected
and `c > 0`, and is an arbitrary point otherwise. -/
noncomputable def space {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : GromovHausdorff.GHSpace :=
  if h : G.Connected ∧ 0 < c then
    letI := graphMetric h.1 h.2
    haveI := h.1.nonempty
    GromovHausdorff.toGHSpace (Fin n)
  else default

/-- The compact metric space `p` is the tree coded by `e : [0, 1] → [0, ∞)`: the quotient of `[0, 1]`
in which `u ≤ v` have distance `e u + e v - 2 min e` with the minimum over `[u, v]`. -/
def CodedBy (e : ℝ≥0 → ℝ) (p : GromovHausdorff.GHSpace) : Prop :=
  ∃ π : Set.Icc (0 : ℝ≥0) 1 → p.Rep, Function.Surjective π ∧
    ∀ u v, u ≤ v → dist (π u) (π v) = e u + e v - 2 * ⨅ w : Set.Icc u.1 v.1, e w

/-- `T` is a Brownian continuum random tree: it is coded by a normalized Brownian excursion, the
norm of a Brownian bridge in dimension three. -/
def IsCRT {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → GromovHausdorff.GHSpace) : Prop :=
  Measurable[_, borel _] T ∧
  ∃ B : Fin 3 → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) ∧ iIndepFun (fun i ω u => B i u ω) P ∧
    ∀ᵐ ω ∂P, CodedBy (fun u => √(∑ i, (B i u ω - u * B i 1 ω) ^ 2)) (T ω)

/-- The expected value of `F` at a uniformly random connected graph of the class with vertex set
`Fin n`. -/
noncomputable def average (𝒢 : GraphClass) (n : ℕ) (F : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (∑ᶠ G : {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ G.Connected}, F G) / connected 𝒢 n

/-- For some `s > 0`, the random connected graph with `n` vertices and `s n^{-1/2}` times the graph
distance converges in distribution to a Brownian continuum random tree. -/
def ScalingLimit (𝒢 : GraphClass) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (T : Ω → GromovHausdorff.GHSpace), IsProbabilityMeasure P ∧ IsCRT P T ∧
      ∀ f : GromovHausdorff.GHSpace →ᵇ ℝ,
        Tendsto (fun n : ℕ => average 𝒢 n fun G => f (space G (s / √n))) atTop
          (𝓝 (∫ ω, f (T ω) ∂P))

/-- Theorem 5.1 of the published paper. It gives `s` explicitly, which is not used. The orders `n` in
the theorem are those for which there is a graph. Here there is one for all large `n`. -/
def Theorem51 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → LabelledSubcritical 𝒢 → (∃ n₀, ∀ n, n₀ ≤ n → 0 < connected 𝒢 n) →
    ScalingLimit 𝒢

/-! ### The results -/

/-- **Theorem 1**, from the published Theorem 13: part (a) for all graphs and part (b) for connected
graphs, with the same `ρ`. -/
theorem unlabelled_count (dfkkr13 : Theorem13) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ρ : ℝ, 1 < ρ ∧
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
        (unlabelled (width t) n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * ρ ^ n)) atTop (𝓝 c)) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
        (unlabelled (conn (width t)) n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * ρ ^ n)) atTop (𝓝 c) :=
  BTW.mainUnlabelled (fun 𝒢 hb hs h => dfkkr13 𝒢
    ⟨fun _ _ _ _ => hb.iso, hb.link, fun _ _ => hb.blocks⟩ ⟨hs.i, hs.ii, hs.iii, hs.b⟩ h) t ht

/-- The class is block-stable and satisfies Definition 10, with no hypothesis. -/
theorem unlabelled_subcritical (t : ℕ) (ht : 1 ≤ t) :
    BlockStable (width t) ∧ UnlabelledSubcritical (width t) :=
  have hb := BTW.blockStable ht
  have hs := BTW.unlabelledSubcritical ht
  ⟨⟨fun _ _ _ _ => hb.iso, hb.link, fun _ _ => hb.blocks⟩, hs.i, hs.ii, hs.iii, hs.b⟩

/-- **Theorem 2**, first sentence, with no hypothesis. -/
theorem labelled_subcritical (t : ℕ) (ht : 1 ≤ t) : LabelledSubcritical (width t) :=
  BTW.labelledSubcritical ht

/-- **Theorem 2.** The count is from the published Theorem 8. -/
theorem labelled_count (dfkkr8 : Theorem8) (t : ℕ) (ht : 1 ≤ t) :
    LabelledSubcritical (width t) ∧ ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
      Tendsto (fun n : ℕ => (labelled (width t) n : ℝ) /
        ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n * n.factorial)) atTop (𝓝 c) :=
  ⟨labelled_subcritical t ht, BTW.mainLabelled (fun 𝒢 hb hs h => dfkkr8 𝒢
    ⟨fun _ _ _ _ => hb.iso, hb.link, fun _ _ => hb.blocks⟩ hs h) t ht⟩

/-- **Corollary 1**, from the published Theorem 5.1. -/
theorem scaling_limit (psw51 : Theorem51) (t : ℕ) (ht : 1 ≤ t) : ScalingLimit (width t) :=
  BTW.scalingLimit (fun 𝒢 hb hs h => psw51 𝒢
    ⟨fun _ _ _ _ => hb.iso, hb.link, fun _ _ => hb.blocks⟩ hs h) ht

end Challenge

/-- info: 'Challenge.unlabelled_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.unlabelled_count

/-- info: 'Challenge.unlabelled_subcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.unlabelled_subcritical

/-- info: 'Challenge.labelled_subcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.labelled_subcritical

/-- info: 'Challenge.labelled_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.labelled_count

/-- info: 'Challenge.scaling_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.scaling_limit
