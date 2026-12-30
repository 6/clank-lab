import Statements
import Example
import Deep

/-!
# The statement

`M` is a smooth handlebody of genus `g ≥ 2`, that is, a smooth 3-manifold homeomorphic to the product
of a disk with `g` holes and an interval, and `i` is a smooth embedding of the surface `S` onto its
boundary. `diskGraph i` is the disk graph: its
vertices are the classes, under free homotopy in either direction, of the essential simple closed
curves on `S` that bound a disk in `M`, and two different classes are joined when they have
disjoint representatives. The file `Surface.lean` defines these notions and states the twelve
published facts about curves, surfaces and disks that are assumed. They are the hypotheses from `ge`
to `um`; the last two are one theorem, for `S` and for `M`.

The conclusion is written out in terms of Mathlib's graphs, walks and distances.
-/

universe u

open scoped Manifold ContDiff

namespace DiskGraphs

example {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {g : ℕ} (hg : 2 ≤ g)
    (hM : Nonempty (M ≃ₜ {z : ℂ | ‖z‖ ≤ 3 * g + 2 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ g → 1 ≤ ‖z - 3 * k‖} ×
      Set.Icc (0 : ℝ) 1))
    (i : C(S, M)) (hi : Topology.IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : Set.range i = (𝓡∂ 3).boundary M)
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    [Nonempty (DiskVertex i)] :
    (diskGraph i).Connected ∧
    ∀ (x y z : DiskVertex i) (α : (diskGraph i).Walk x y) (β : (diskGraph i).Walk x z)
      (γ : (diskGraph i).Walk y z), α.length = (diskGraph i).dist x y →
      β.length = (diskGraph i).dist x z → γ.length = (diskGraph i).dist y z →
      ∀ a ∈ α.support, ∃ b, (b ∈ β.support ∨ b ∈ γ.support) ∧ (diskGraph i).dist a b ≤ 1540000 :=
  handlebody_thin hg hM hi hs hd hb ge sa mc bc bl tb sr ai co dehn tn us um ‹_›

/-- The disk graph is hyperbolic, with one constant for all handlebodies. -/
example {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {g : ℕ} (hg : 2 ≤ g)
    (hM : Nonempty (M ≃ₜ {z : ℂ | ‖z‖ ≤ 3 * g + 2 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ g → 1 ≤ ‖z - 3 * k‖} ×
      Set.Icc (0 : ℝ) 1))
    (i : C(S, M)) (hi : Topology.IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : Set.range i = (𝓡∂ 3).boundary M)
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    (w x y z : DiskVertex i) :
    (diskGraph i).dist x z + (diskGraph i).dist y w ≤
      max ((diskGraph i).dist x y + (diskGraph i).dist z w)
        ((diskGraph i).dist y z + (diskGraph i).dist x w) + 2 * 4620001 :=
  handlebody_hyperbolic hg hM hi hs hd hb ge sa mc bc bl tb sr ai co dehn tn us um w x y z

/-- The same for a compact smooth 3-manifold `M` and a closed surface `S` that `i` embeds onto a union
of components of its boundary. -/
example {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace S] [CompactSpace M]
    (i : C(S, M)) (hi : Topology.IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : Set.range i ⊆ (𝓡∂ 3).boundary M)
    (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ Set.range i})
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    [Nonempty (DiskVertex i)] :
    (diskGraph i).Connected ∧
    ∀ (x y z : DiskVertex i) (α : (diskGraph i).Walk x y) (β : (diskGraph i).Walk x z)
      (γ : (diskGraph i).Walk y z), α.length = (diskGraph i).dist x y →
      β.length = (diskGraph i).dist x z → γ.length = (diskGraph i).dist y z →
      ∀ a ∈ α.support, ∃ b, (b ∈ β.support ∨ b ∈ γ.support) ∧ (diskGraph i).dist a b ≤ 1540000 :=
  uniformly_thin hi hs hd hb ho ge sa mc bc bl tb sr ai co dehn tn us um

/-- The disk graph is hyperbolic, with one constant for all these `S` and `M`. -/
example {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace S] [CompactSpace M]
    (i : C(S, M)) (hi : Topology.IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : Set.range i ⊆ (𝓡∂ 3).boundary M)
    (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ Set.range i})
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    (w x y z : DiskVertex i) :
    (diskGraph i).dist x z + (diskGraph i).dist y w ≤
      max ((diskGraph i).dist x y + (diskGraph i).dist z w)
        ((diskGraph i).dist y z + (diskGraph i).dist x w) + 2 * 4620001 :=
  uniformly_hyperbolic hi hs hd hb ho ge sa mc bc bl tb sr ai co dehn tn us um w x y z

/-- The part about graphs alone: a graph whose finite families of vertices have drawings, as
defined in `Picture.lean`. -/
example {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (h : ∀ (A : Finset V), ∀ x ∈ A,
      ∃ (Λ : Type u) (_ : Group Λ) (d : Drawing V Λ), Picture G x A d) :
    G.Connected ∧ ThinTriangles G 1540000 :=
  ⟨connected_of_pictures h, thin_of_pictures h⟩

/-- The hypothesis can be met, also when a cut occurs. -/
example : HasPictures.{0} Example.G₄ ∧ (Example.pic.{0} {0, 1} 0).Ok {(0, 1)} 1 :=
  ⟨Example.hasPictures, Example.really_cut.{0, 0, 0, 0}.1⟩

/-- The hypotheses of Proposition 8 can be met: a drawing in which, after all cuts, a curve of the
member `M = (0, 2)` is at distance at least ten from `M`. `Deep.persists` and `Deep.leaves` say the
same for Lemmas 6 and 7. -/
example : ∃ (x : Deep.Vert) (A : Finset Deep.Vert) (d : Drawing Deep.Vert (Multiplicative ℤ))
    (T : Finset (ℕ × ℕ)), x ∈ A ∧ Picture Deep.Gr x A d ∧ Deep.Gr.Connected ∧
      ((0, 0) : Deep.Vert) ∈ A ∧ ((0, 1) : Deep.Vert) ∈ A ∧ ((0, 2) : Deep.Vert) ∈ A ∧
      Deep.Gr.Adj (0, 2) (0, 0) ∧ Deep.Gr.Adj (0, 2) (0, 1) ∧ Hist d T ∧
      ∃ m, d.cls (0, 2) T 1 = some m ∧ 10 ≤ Deep.Gr.dist (0, 2) m :=
  ⟨_, _, _, _, Deep.moved (L := 10) (by norm_num)⟩

/-- The conclusion is not empty: in a hexagon the triangle on every second vertex is not
`0`-thin. -/
example : ¬ ThinTriangles (SimpleGraph.cycleGraph 6) 0 := by
  have e : ∀ i j : Fin 6, j = i + 1 → (SimpleGraph.cycleGraph 6).Adj i j := by decide
  have two : ∀ i : Fin 6, (SimpleGraph.cycleGraph 6).dist i (i + 2) = 2 := by
    intro i
    let w : (SimpleGraph.cycleGraph 6).Walk i (i + 2) :=
      .cons (e i (i + 1) rfl) (.cons (e (i + 1) (i + 2) (by revert i; decide)) .nil)
    have hle := SimpleGraph.dist_le w
    have hw : w.length = 2 := rfl
    have h0 : (SimpleGraph.cycleGraph 6).dist i (i + 2) ≠ 0 := by
      rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff ⟨w⟩]; clear hle hw w; revert i; decide
    have h1 : (SimpleGraph.cycleGraph 6).dist i (i + 2) ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; clear h0 hle hw w; revert i; decide
    omega
  intro h
  obtain ⟨b, hb, hd⟩ := h 0 2 4
    (.cons (e 0 1 rfl) (.cons (e 1 2 rfl) .nil))
    (.cons (e 5 0 rfl).symm (.cons (e 4 5 rfl).symm .nil))
    (.cons (e 2 3 rfl) (.cons (e 3 4 rfl) .nil))
    (two 0).symm (by rw [SimpleGraph.dist_comm]; exact (two 4).symm)
    (two 2).symm 1 (by simp)
  have : b = 1 := by
    have hr : (SimpleGraph.cycleGraph 6).Reachable 1 b := by
      rcases hb with hb | hb
      · exact ⟨(SimpleGraph.Walk.cons (e 0 1 rfl).symm .nil).append (.takeUntil _ b hb)⟩
      · exact ⟨(SimpleGraph.Walk.cons (e 1 2 rfl) .nil).append (.takeUntil _ b hb)⟩
    exact (hr.dist_eq_zero_iff.1 (Nat.le_zero.1 hd)).symm
  subst this
  simp at hb

/-- info: 'DiskGraphs.handlebody_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handlebody_thin

/-- info: 'DiskGraphs.handlebody_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handlebody_hyperbolic

/-- info: 'DiskGraphs.handlebody_drawing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handlebody_drawing

/-- info: 'DiskGraphs.handlebody_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handlebody_bounds

/-- info: 'DiskGraphs.closed_surface_general_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_surface_general_position

/-- info: 'DiskGraphs.stage_persist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_persist

/-- info: 'DiskGraphs.stage_crossing_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_crossing_unique

/-- info: 'DiskGraphs.stage_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_pair

/-- info: 'DiskGraphs.Deep.moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.moved

/-- info: 'DiskGraphs.Deep.persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.persists

/-- info: 'DiskGraphs.Deep.leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.leaves

/-- info: 'DiskGraphs.uniformly_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniformly_thin

/-- info: 'DiskGraphs.uniformly_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniformly_hyperbolic

/-- info: 'DiskGraphs.pictures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pictures

/-- info: 'DiskGraphs.thin_of_pictures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thin_of_pictures

/-- info: 'DiskGraphs.connected_of_pictures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms connected_of_pictures

end DiskGraphs
