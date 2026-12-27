import BoundedTreewidth.MainLab

/-!
# The scaling limit of the connected labelled graphs

K. Panagiotou, B. Stufler and K. Weller, *Scaling limits of random graphs from subcritical classes*,
Ann. Probab. 44 (2016), 3291–3334, arXiv:1411.1865. This file states Theorem 5.1 of that paper for
all block-stable classes, with the definitions it needs. The theorem is not proved here, and it is an
explicit hypothesis of the corollary at the end.
-/

namespace BTW

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Published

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
  (∑ᶠ G : {G : SimpleGraph (Fin n) // 𝒢 _ G ∧ G.Connected}, F G) / labConn 𝒢 n

/-- For some `s > 0`, the random connected graph with `n` vertices and `s n^{-1/2}` times the graph
distance converges in distribution to a Brownian continuum random tree. -/
def ScalingLimit (𝒢 : GraphClass) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (T : Ω → GromovHausdorff.GHSpace), IsProbabilityMeasure P ∧ IsCRT P T ∧
      ∀ f : GromovHausdorff.GHSpace →ᵇ ℝ,
        Tendsto (fun n : ℕ => average 𝒢 n fun G => f (space G (s / √n))) atTop
          (𝓝 (∫ ω, f (T ω) ∂P))

/-- [Theorem 5.1] "Let `C` be a subcritical class of connected graphs. Then
`σ / (2 κ √n) C_n → T_e` with respect to the Gromov–Hausdorff metric." The theorem gives the
constant `s = σ / (2 κ)`, which we don't use. The orders `n` in the theorem are those for which there
is a graph. We ask that there is one for all large `n`. -/
def PSWTheorem51 : Prop :=
  ∀ 𝒢 : GraphClass, BlockStable 𝒢 → LabelledSubcritical 𝒢 →
    (∃ n₀, ∀ n, n₀ ≤ n → 0 < labConn 𝒢 n) → ScalingLimit 𝒢

/-! ### Checks of the definitions -/

/-- `space G c` is the metric space it should be. -/
theorem space_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {c : ℝ} (hc : 0 < c) :
    ∃ φ : Fin n ≃ (space G c).Rep, ∀ u v, dist (φ u) (φ v) = c * G.dist u v := by
  let := graphMetric hG hc
  have := hG.nonempty
  have h : space G c = GromovHausdorff.toGHSpace (Fin n) := dite_eq_left ⟨hG, hc⟩
  rw [h]
  have h2 := GromovHausdorff.GHSpace.toGHSpace_rep (GromovHausdorff.toGHSpace (Fin n))
  obtain ⟨Φ⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 h2.symm
  exact ⟨Φ.toEquiv, fun u v => Φ.isometry.dist_eq u v⟩

/-- A function codes at most one compact metric space. -/
theorem CodedBy.unique {e : ℝ≥0 → ℝ} {p q : GromovHausdorff.GHSpace} (hp : CodedBy e p)
    (hq : CodedBy e q) : p = q := by
  obtain ⟨π, hπ, h1⟩ := hp
  obtain ⟨κ, hκ, h2⟩ := hq
  have hd : ∀ u v, dist (π u) (π v) = dist (κ u) (κ v) := fun u v => by
    rcases le_total u v with h | h
    · rw [h1 u v h, h2 u v h]
    · rw [dist_comm, h1 v u h, dist_comm, h2 v u h]
  let F : p.Rep → q.Rep := fun x => κ (Function.surjInv hπ x)
  have hF : Isometry F := Isometry.of_dist_eq fun x y => by
    rw [← hd, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
  have hs : Function.Surjective F := fun y => by
    obtain ⟨u, rfl⟩ := hκ y
    refine ⟨π u, ?_⟩
    rw [← dist_eq_zero, ← hd, Function.surjInv_eq hπ, dist_self]
  rw [← p.toGHSpace_rep, ← q.toGHSpace_rep, GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  exact ⟨IsometryEquiv.mk' F (Function.surjInv hs) (Function.surjInv_eq hs) hF⟩

end Published

open Published

/-- **[Corollary 1]** The published Theorem 5.1 is the only hypothesis. -/
theorem scalingLimit (h51 : PSWTheorem51) {t : ℕ} (ht : 1 ≤ t) : ScalingLimit (widthG t) :=
  h51 (widthG t) (blockStable ht) (labelledSubcritical ht) ⟨1, labConn_pos ht⟩

end BTW
