/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The statements of the paper about handlebodies, closed surfaces and stages of the process, with the
hypotheses that they have there. Each follows from a more general theorem of another file, which
does not need all of these hypotheses. So some of them are not used in the proofs below.
-/
import Handlebody

open Set Topology

open scoped Manifold ContDiff

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DiskGraphs

universe u

/-! ### Handlebodies -/

/-- A closed disk in the plane with `g` round holes: the points `z` with `|z| ≤ 3g + 2` and
`|z - 3k| ≥ 1` for `k = 1, …, g`. -/
def HoledDisk (g : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ 3 * g + 2 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ g → 1 ≤ ‖z - 3 * k‖}

/-- `M` is a handlebody of genus `g`: it is homeomorphic to the product of the disk with `g` holes
and an interval. -/
def IsHandlebody (g : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  Nonempty (M ≃ₜ HoledDisk g × Icc (0 : ℝ) 1)

theorem HoledDisk.isCompact (g : ℕ) : IsCompact (HoledDisk g) := by
  refine (isCompact_closedBall (0 : ℂ) (3 * g + 2)).of_isClosed_subset ?_ fun z hz => by
    simpa using hz.1
  have : HoledDisk g = {z : ℂ | ‖z‖ ≤ 3 * g + 2} ∩
      ⋂ k : ℕ, ⋂ _ : 1 ≤ k, ⋂ _ : k ≤ g, {z : ℂ | 1 ≤ ‖z - 3 * k‖} := by
    ext z; simp [HoledDisk]
  rw [this]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter <| isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem IsHandlebody.compactSpace {g : ℕ} {M : Type u} [TopologicalSpace M]
    (h : IsHandlebody g M) : CompactSpace M := by
  obtain ⟨e⟩ := h
  have := isCompact_iff_compactSpace.1 (HoledDisk.isCompact g)
  exact e.symm.compactSpace

theorem IsHandlebody.t2Space {g : ℕ} {M : Type u} [TopologicalSpace M]
    (h : IsHandlebody g M) : T2Space M := by
  obtain ⟨e⟩ := h
  exact e.symm.t2Space

section

variable {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {i : C(S, M)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The boundary surface of a smooth handlebody is compact. -/
theorem compact_boundary [CompactSpace M] (hi : IsEmbedding i)
    (hb : range i = (𝓡∂ 3).boundary M) : CompactSpace S := by
  have : IsClosed (range i) := by
    rw [hb]; exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  exact (IsClosedEmbedding.mk hi this).compactSpace

/-- **Proposition 3.** Let `M` be a smooth handlebody of genus `g ≥ 2` whose boundary is the
smoothly embedded surface `S`. For every finite set `A` of vertices of the disk graph and every
`x ∈ A` there is a drawing. The hypotheses from `ge` to `um` are the published facts about `S` and
`M` stated in `Surface.lean`. -/
theorem handlebody_drawing {g : ℕ} (hg : 2 ≤ g) (hM : IsHandlebody g M)
    (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i = (𝓡∂ 3).boundary M)
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    (A : Finset (DiskVertex i)) (x : DiskVertex i) (hx : x ∈ A) :
    ∃ (Λ : Type u) (_ : Group Λ) (d : Drawing (DiskVertex i) Λ), Picture (diskGraph i) x A d := by
  have := hM.compactSpace
  have := hM.t2Space
  have := hi.t2Space
  have := compact_boundary hi hb
  exact pictures hi hs hd hb.subset (by simp [hb]) ge sa mc bc bl tb sr ai co dehn tn us um A x hx

/-- **Theorem 1.** Let `M` be a smooth handlebody of genus `g ≥ 2` whose boundary is the smoothly
embedded surface `S`. If the disk graph has a vertex, it is connected and all its geodesic triangles
are `1540000`-thin, a number that does not depend on `g`. -/
theorem handlebody_thin {g : ℕ} (hg : 2 ≤ g) (hM : IsHandlebody g M)
    (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i = (𝓡∂ 3).boundary M)
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    (hv : Nonempty (DiskVertex i)) :
    (diskGraph i).Connected ∧ ThinTriangles (diskGraph i) 1540000 := by
  have h : HasPictures.{u} (diskGraph i) :=
    handlebody_drawing hg hM hi hs hd hb ge sa mc bc bl tb sr ai co dehn tn us um
  exact ⟨connected_of_pictures h, thin_of_pictures h⟩

/-- **Corollary 2.** The four-point inequality for all vertices of the disk graph of a smooth
handlebody of genus at least two. -/
theorem handlebody_hyperbolic {g : ℕ} (hg : 2 ≤ g) (hM : IsHandlebody g M)
    (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i = (𝓡∂ 3).boundary M)
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    (w x y z : DiskVertex i) :
    (diskGraph i).dist x z + (diskGraph i).dist y w ≤
      max ((diskGraph i).dist x y + (diskGraph i).dist z w)
        ((diskGraph i).dist y z + (diskGraph i).dist x w) + 2 * 4620001 := by
  obtain ⟨c, t⟩ := handlebody_thin hg hM hi hs hd hb ge sa mc bc bl tb sr ai co dehn tn us um ⟨w⟩
  exact four_point c t w x y z

/-- **Lemma 13.** Let `M` be a smooth handlebody of genus `g ≥ 2` whose boundary is the smoothly
embedded surface `S`. An essential simple closed curve on `S` that is null-homotopic in `M` bounds a
disk in `M` with a product neighborhood, as `Bounds` says. -/
theorem handlebody_bounds {g : ℕ} (hg : 2 ≤ g) (hM : IsHandlebody g M)
    (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i = (𝓡∂ 3).boundary M)
    (sr : SmoothRepresentative S) (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M))
    (dehn : DehnLemma M) (tn : TubularNeighborhood M)
    (f : Loop S) (hf : f.Simple) (he : ¬ f.Nullhomotopic) (hn : (i.comp f).Nullhomotopic) :
    Bounds i f := by
  have := hM.compactSpace
  have := hM.t2Space
  have := compact_boundary hi hb
  exact essential_bounds hi hs hd hb.subset (by simp [hb]) sr ai co dehn tn f hf he hn

end

/-! ### Closed oriented surfaces -/

/-- The smooth surface `S` has an oriented atlas: it is covered by charts of its smooth structure
whose changes of coordinates all have a positive Jacobian determinant. -/
def Oriented (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] : Prop :=
  ∃ 𝒜 ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ S, (∀ s, ∃ e ∈ 𝒜, s ∈ e.source) ∧
    ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ z ∈ (e.symm.trans e').source, 0 < (fderiv ℝ (e.symm.trans e') z).det

/-- **Lemma 12.** On a closed oriented smooth surface `S`, every finite family of closed curves is
homotopic, curve by curve, to a regular system. -/
theorem closed_surface_general_position {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (ho : Oriented S) (ge : GenericDense S) (sa : SmoothApproximation S)
    (n : ℕ) (f : Fin n → Loop S) :
    ∃ h : Fin n → Loop S, RegularSystem h ∧ ∀ j, (h j).Homotopic (f j) := by
  obtain ⟨h, r, k⟩ := general_position ge sa n f
  exact ⟨h, r, fun j => (k j).symm⟩

/-! ### Stages of the process -/

section Stages

open Drawing

variable {V Λ : Type*} [Group Λ] {G : SimpleGraph V} {d : Drawing V Λ} {x : V} {A : Finset V}
  {T : Finset (ℕ × ℕ)}

/-- **Lemma 6.** Let `T` be the set of cuts made up to some stage, and let `inside T a` be the set
of those in the interval of a cut `a ∈ T`. If two members `v ≠ w` other than `x` have disjoint
essential current curves after the cuts in `inside T a` alone, then also after all cuts in `T`. -/
theorem stage_persist (hx : x ∈ A) (P : Picture G x A d) (hT : Hist d T) {a : ℕ × ℕ} (ha : a ∈ T)
    {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x)
    (h : Pair d (inside T a) v w) : Pair d T v w := by
  have i := hT.inv P
  have := h.persist P hvw i (i.inside a) inside_sub T hT le_rfl
  rwa [Finset.union_eq_right.2 inside_sub] at this

theorem far_of_edist {a b : V} (h : 3 ≤ G.edist a b) : Far G a b := by
  have one : ∀ {u v : V}, Near G u v → G.edist u v ≤ 1 := by
    rintro u v (rfl | h)
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 h).le
  intro y ha hb
  have := G.edist_triangle (u := a) (v := y) (w := b)
  have := h.trans (this.trans (add_le_add (one ha.symm) (one hb)))
  exact absurd this (by norm_num)

/-- **Lemma 7.** Let `T` be the set of cuts made up to some stage, and let `C = inside T a` be the
set of those in the interval of a cut `a ∈ T` of the member `M`. Let `k` be an essential current
curve of `M` after the cuts in `C`, at distance at least three from `M`. Let `ce` and `cb` be the
chords of leaves of the neighbors `E ≠ B` of `M` whose arcs do not contain the base points
(`Inner`). Then the two arcs cross at most once. -/
theorem stage_crossing_unique (hx : x ∈ A) (P : Picture G x A d) {M E B : V} (hM : M ∈ A)
    (hE : E ∈ A) (hB : B ∈ A) (hEB : E ≠ B) (hME : G.Adj M E) (hMB : G.Adj M B)
    (hT : Hist d T) {a : ℕ × ℕ} (ha : a ∈ T) (haM : d.own a.1 = M)
    {z : ℕ} (hz : z % 4 ≠ 0) {k : V} (hk : d.cls M (inside T a) z = some k)
    (h3 : 3 ≤ G.edist M k)
    {ce cb : ℕ × ℕ} (hce : Inner d (inside T a) E ce) (hcb : Inner d (inside T a) B cb) :
    {q : ℕ × ℕ | d.Cr E B q.1 q.2 ∧ d.Ins ce q.1 ∧ d.Ins cb q.2}.encard ≤ 1 := by
  have i := (hT.inv P).inside a
  refine Set.encard_le_one_iff.2 fun q q' hq hq' => ?_
  have := crossing_unique P i (mem_inside.2 ⟨ha, le_rfl, le_rfl⟩) haM
    (fun c hc => (mem_inside.1 hc).2) hME hMB hEB hce hcb hz hk (far_of_edist h3) hq.1 hq'.1
    hq.2.1 hq'.2.1 hq.2.2 hq'.2.2
  exact Prod.ext this.1 this.2

/-- **Proposition 8.** Let `(A, x)` have a drawing in the connected graph `G`, and let `E ≠ B` be
members adjacent to the member `M`. If at some stage `M` has an essential current curve `m` at
distance at least ten from `M`, then at this stage `E` and `B` have disjoint essential current
curves. -/
theorem stage_pair (hx : x ∈ A) (P : Picture G x A d) (hG : G.Connected) {M E B : V} (hM : M ∈ A)
    (hE : E ∈ A) (hB : B ∈ A) (hEB : E ≠ B) (hME : G.Adj M E) (hMB : G.Adj M B)
    (hT : Hist d T) {z : ℕ} (hz : z % 4 ≠ 0) {m : V} (hm : d.cls M T z = some m)
    (h10 : 10 ≤ G.dist M m) : Pair d T E B :=
  pair_of_moved P hG hT hM hE hB hME hMB hEB hz hm h10

end Stages

end DiskGraphs
