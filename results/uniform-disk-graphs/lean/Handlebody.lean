/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The disk graph of a surface `S` in the boundary of a 3-manifold has pictures, so its triangles
are uniformly thin.
-/
import Generic
import FourPoint
import Regular
import Collar
import Parent
import Disk

open Set Topology

open scoped Manifold ContDiff

namespace DiskGraphs

universe u

/-! ### Covering spaces of a surface or a 3-manifold -/

section Covers

variable {X F : Type u} [TopologicalSpace X] [TopologicalSpace F] {q : F → X}

theorem cover_path (hq : IsCoveringMap q) [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace F := by
  have ex : ∀ y : F, ∃ φ : OpenPartialHomeomorph F X, y ∈ φ.source := fun y => by
    obtain ⟨φ, h, -⟩ := hq.isLocalHomeomorph y
    exact ⟨φ, h⟩
  choose φ hφ using ex
  letI : ChartedSpace X F :=
    { atlas := range φ
      chartAt := φ
      mem_chart_source := hφ
      chart_mem_atlas := fun y => ⟨y, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace X F

theorem cover_t2 (hq : IsCoveringMap q) [T2Space X] : T2Space F := by
  refine ⟨fun a b ab => ?_⟩
  by_cases h : q a = q b
  · exact hq.isSeparatedMap a b h ab
  · obtain ⟨U, V, oU, oV, hU, hV, d⟩ := t2_separation h
    exact ⟨q ⁻¹' U, q ⁻¹' V, oU.preimage hq.continuous, oV.preimage hq.continuous, hU, hV,
      d.preimage q⟩

end Covers

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}

/-! ### Minimal position -/

theorem disjoint_of_minPos {f g : Loop S} (h : MinPos f g) {f' g' : Loop S} (hf : f'.Same f)
    (hg : g'.Same g) (d : Disjoint (range f') (range g')) : Disjoint (range f) (range g) := by
  have or : ∀ {f f' : Loop S}, f'.Same f → ∃ f'' : Loop S, ContinuousMap.Homotopic f f'' ∧
      range f'' = range f' := by
    rintro f f' (h | h)
    · exact ⟨f', h.symm, rfl⟩
    · refine ⟨f'.rev, h.symm, ?_⟩
      ext P; constructor
      · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨-t, congrArg f' (neg_neg t)⟩
  obtain ⟨f₁, a1, a2⟩ := or hf
  obtain ⟨g₁, b1, b2⟩ := or hg
  have e : Loop.meet f₁ g₁ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨s, t⟩ k
    have m1 : f₁ s ∈ range f' := by rw [← a2]; exact ⟨s, rfl⟩
    have m2 : f₁ s ∈ range g' := by rw [← b2]; exact ⟨t, (show f₁ s = g₁ t from k).symm⟩
    exact disjoint_left.1 d m1 m2
  have := h f₁ g₁ a1 b1
  rw [e, encard_empty, nonpos_iff_eq_zero, encard_eq_zero] at this
  rw [disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact (eq_empty_iff_forall_notMem.1 this) (s, t) ht.symm

omit [T2Space S] in
theorem bigon_congr {f g f' g' : Loop S} (hf : range f = range f') (hg : range g = range g')
    (h : Bigon f g) : Bigon f' g' := by
  unfold Bigon at h ⊢
  rw [← hf, ← hg]; exact h

omit [T2Space S] in
theorem transverse_congr {f g f' g' : Loop S} (sf : f'.Simple) (sg : g'.Simple)
    (hf : range f = range f') (hg : range g = range g') (h : Transverse f g) :
    Transverse f' g' := by
  refine ⟨?_, fun P => by rw [← hf, ← hg]; exact h.2 P⟩
  have fin : (range f' ∩ range g').Finite := by
    rw [← hf, ← hg]
    refine (h.1.image fun q => f q.1).subset ?_
    rintro P ⟨⟨s, rfl⟩, t, ht⟩
    exact ⟨(s, t), ht.symm, rfl⟩
  refine Finite.of_finite_image (f := fun q : UnitAddCircle × UnitAddCircle => f' q.1)
    (fin.subset ?_) ?_
  · rintro _ ⟨⟨s, t⟩, k, rfl⟩
    exact ⟨⟨s, rfl⟩, t, (show f' s = g' t from k).symm⟩
  · rintro ⟨s, t⟩ k ⟨s', t'⟩ k' e
    have e : f' s = f' s' := e
    have k : f' s = g' t := k
    have k' : f' s' = g' t' := k'
    exact Prod.ext (sf e) (sg (k.symm.trans (e.trans k')))

/-! ### The pictures -/

/-- Every finite family of vertices of the disk graph has a drawing. The hypotheses other than
`hi` are facts from `Surface.lean` about `S` and `M`, except `dehn`, which `essential_bounds`
proves from them. -/
theorem pictures_of [LocallyPathConnectedSpace S] [LocallyPathConnectedSpace M] [T2Space M]
    (hi : IsEmbedding i) (gp : GeneralPosition S) (mc : MinimalCrossing S)
    (bc : BigonCriterion S) (bl : BigonLift S)
    (tb : TrivialBounds S) (dehn : DiskTheorems i) (us : HasUniversalCover S)
    (um : HasUniversalCover M) : HasPictures.{u} (diskGraph i) := by
  classical
  intro A x hx
  obtain ⟨E, _, p, _, hp, sp⟩ := um
  obtain ⟨F, _, q, _, hq, sq⟩ := us
  have := cover_path hp
  have := cover_t2 hp
  have := cover_path hq
  -- representatives in minimal position
  have ex : ∀ v : DiskVertex i, ∃ m : Meridian i, Quot.mk _ m = v := Quot.exists_rep
  choose rep hrep using ex
  let e := A.equivFin
  obtain ⟨g, rg, hg, mg⟩ := minimal_position gp mc dehn hi (n := A.card)
    (fun k => (rep (e.symm k)).curve) (fun k => (rep _).simple) (fun k => (rep _).essential)
    fun k => null_of_bounds hi (rep _).simple (rep _).bounds
  let c : DiskVertex i → Loop S := fun v => if h : v ∈ A then g (e ⟨v, h⟩) else (rep v).curve
  have ce : ∀ v (h : v ∈ A), c v = g (e ⟨v, h⟩) := fun v h => dif_pos h
  have same : ∀ v ∈ A, (c v).Same (rep v).curve := by
    intro v h
    have := hg (e ⟨v, h⟩)
    rw [e.symm_apply_apply] at this
    rw [ce v h]; exact Or.inl this.symm
  have ne : ∀ v (h : v ∈ A) w (h' : w ∈ A), v ≠ w → e ⟨v, h⟩ ≠ e ⟨w, h'⟩ := fun v h w h' n k =>
    n (congrArg Subtype.val (e.injective k))
  have sc : ∀ v ∈ A, (c v).Simple := fun v h => by rw [ce v h]; exact rg.simple _
  have tr : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Transverse (c v) (c w) := fun v h w h' n => by
    rw [ce v h, ce w h']; exact rg.cross _ _ (ne v h w h' n)
  have mp : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → MinPos (c v) (c w) := fun v h w h' n => by
    rw [ce v h, ce w h']; exact mg _ _ (ne v h w h' n)
  have nl : ∀ v ∈ A, (i.comp (c v)).Nullhomotopic := fun v h =>
    (same v h).null i (null_of_bounds hi (rep v).simple (rep v).bounds)
  have es : ∀ v ∈ A, ¬ (c v).Nullhomotopic := fun v h n => by
    refine (rep v).essential ?_
    have := Loop.Same.null (ContinuousMap.id S) (same v h).symm
      (by rw [ContinuousMap.id_comp]; exact n)
    rwa [ContinuousMap.id_comp] at this
  let mer : ∀ v ∈ A, Meridian i := fun v h => ⟨c v, sc v h, es v h, dehn.1 _ (sc v h) (es v h) (nl v h)⟩
  have hmer : ∀ v (h : v ∈ A), (Quot.mk _ (mer v h) : DiskVertex i) = v := fun v h =>
    (mk_eq.2 (same v h)).trans (hrep v)
  obtain ⟨N, own, pl, up, H, Cr, Φ, Φ', ξ, γ, γ', L, T, Z₀⟩ := exists_scene hp sp hi dehn hx c sc
    (fun v h => by rw [ce v h]; exact rg.flat _) tr (fun u hu v hv w hw uv vw uw P => by
      rw [ce u hu, ce v hv, ce w hw]
      exact rg.triple _ _ _ (ne _ _ _ _ uv) (ne _ _ _ _ vw) (ne _ _ _ _ uw) P) es nl
  -- the classes of the drawn curves
  let d₀ : Drawing (DiskVertex i) (deck p) := ⟨N, own, pl, up, H, Cr, fun _ _ _ => none⟩
  let cls : DiskVertex i → Finset (ℕ × ℕ) → ℕ → Option (DiskVertex i) := fun v C z =>
    if v ∈ A then classOf i (crv d₀ Φ ξ γ L C v z '' Ico 0 (L v)) else none
  let d : Drawing (DiskVertex i) (deck p) := ⟨N, own, pl, up, H, Cr, cls⟩
  have Z : Scene p i A x d Φ Φ' ξ γ γ' L := Z₀ cls
  have K : Known i A d Φ ξ γ L :=
    { mer := fun v h => ⟨mer v h, hmer v h, T v h⟩
      adj := by
        intro v hv w hw a s t k
        obtain ⟨n, m, m', h1, h2, h3⟩ := a
        have dj := disjoint_of_minPos (mp v hv w hw n)
          (mk_eq.1 (h1.trans (hmer v hv).symm)) (mk_eq.1 (h2.trans (hmer w hw).symm)) h3
        have m1 : γ v s ∈ range (c v) := by rw [← (T v hv).range_eq]; exact ⟨s, rfl⟩
        have m2 : γ v s ∈ range (c w) := by rw [← (T w hw).range_eq, k]; exact ⟨t, rfl⟩
        exact disjoint_left.1 dj m1 m2
      once := by
        intro v hv w hw n F' _ _ q' hq' a b ca cb la lb
        obtain ⟨f, f1, f2, f3, -⟩ := (T v hv).loop (sc v hv)
        obtain ⟨f', f1', f2', f3', -⟩ := (T w hw).loop (sc w hw)
        have nb : ¬ Bigon f f' := fun k =>
          bc _ _ (sc v hv) (sc w hw) (tr v hv w hw n) (mp v hv w hw n)
            (bigon_congr f3 f3' k)
        have := bl f f' f2 f2' (transverse_congr f2 f2' f3.symm f3'.symm (tr v hv w hw n)) nb F' q'
          hq' ⟨fun t => a (L v * t), ca.comp (by fun_prop)⟩
          ⟨fun t => b (L w * t), cb.comp (by fun_prop)⟩
          (fun t => (la _).trans (f1 t).symm) (fun t => (lb _).trans (f1' t).symm)
        have r : ∀ (a : ℝ → F') (l : ℝ), 0 < l → range (fun t => a (l * t)) = range a := by
          intro a l l0
          ext P; constructor
          · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
          · rintro ⟨t, rfl⟩; exact ⟨t / l, by beta_reduce; rw [mul_div_cancel₀ _ l0.ne']⟩
        rw [← r a _ (T v hv).pos, ← r b _ (T w hw).pos]
        exact this
      cls := fun v hv C z => if_pos hv
      cls_out := fun v hv C z => if_neg hv }
  -- the strip in the universal cover of the surface
  have hm : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Strip := mid_strip (by norm_num)
  obtain ⟨y, hy⟩ := sq (Φ (1 / 2, 0))
  obtain ⟨ΦF, cF, -, lF⟩ := lift_strip hq (f := Φ) (Φ.continuousOn.mono (by rw [Z.strip])) hm hy
  have inA : ∀ {v u}, d.Hit v u → v ∈ A ∧ v ≠ x := fun h =>
    ⟨h.2 ▸ Z.own_mem _ h.1, h.2 ▸ Z.guide_free _ h.1⟩
  have crA : ∀ {v w s t}, d.Cr v w s t → (v ∈ A ∧ v ≠ x) ∧ (w ∈ A ∧ w ≠ x) := fun h => by
    obtain ⟨⟨a, b, c, e, -⟩, -⟩ := (Z.cr _ _ _ _).1 h
    exact ⟨⟨a, c⟩, b, e⟩
  refine ⟨deck p, inferInstance, d, ?_⟩
  exact
    { own_mem := Z.own_mem
      guide_free := Z.guide_free
      pl_inj := fun u u' hu hu' o e =>
        (Z.places _ (Z.own_mem u hu) (Z.guide_free u hu)).inj u u' ⟨hu, rfl⟩ ⟨hu', o.symm⟩ e
      pl_mod := fun u hu => (Z.places _ (Z.own_mem u hu) (Z.guide_free u hu)).mod u ⟨hu, rfl⟩
      cr_mod := fun v w s t h => ⟨((Z.cr _ _ _ _).1 h).2.1, ((Z.cr _ _ _ _).1 h).2.2.1⟩
      cr_symm := fun v w s t h => by
        obtain ⟨⟨a, b, c, e, f⟩, g1, g2, g3, g4, g5⟩ := (Z.cr _ _ _ _).1 h
        exact (Z.cr _ _ _ _).2 ⟨⟨b, a, e, c, f.symm⟩, g2, g1, g4, g3, g5.symm⟩
      cr_inj := fun v w s t s' t' h h' => Z.cr_inj h h'
      cr_adj := fun v w a s t h =>
        K.adj v (crA h).1.1 w (crA h).2.1 a s t ((Z.cr _ _ _ _).1 h).2.2.2.2.2
      guide_adj := fun u hu => K.guide_adj Z hx hu
      congr := fun v C C' z z' h h' _ _ a b => K.congr Z h h' a b
      whole := fun v hv C z h => K.whole hv h
      leaf := fun v C z c h _ a => K.leaf Z hp hi dehn hx hq sq cF lF h a
      cut := fun v C c z z' a b h h' _ _ s s' io n =>
        K.cut Z hp hi dehn hq sq cF lF a b h h' s s' io n
      system := fun v C z z' a b h _ _ ha hb => K.system Z h ha hb
      parent := fun v C c z z' a b o h h' _ _ ha hb => K.parent Z hp hi dehn o h h' ha hb
      disjoint := fun v hv w hw C z z' a b vx wx vw h h' _ _ D ha hb =>
        K.disjoint Z hv hw vx wx vw h h' D ha hb
      off := fun v hv C z a h _ f ha => K.off Z hp hi dehn hx hv h f ha
      guide_pair := fun v C u h hu s => Z.guide_pair hp hi dehn hx h hu s
      guide_between := fun v w C a b u h h' ha hb hu sa sb su sab lab au ub D =>
        Z.guide_between hp hi dehn h h' ha hb hu sa sb su sab lab au ub D
      cross_pair := fun v w C z z' q vw h h' _ _ f1 f2 hq => by
        have : (v ∈ A ∧ v ≠ x) ∧ (w ∈ A ∧ w ≠ x) := by
          rcases q with q | q
          · exact crA hq.1
          · exact ⟨inA (h.chord _ hq.1.1 hq.1.2.1).2.1, inA (h'.chord _ hq.2.1.1 hq.2.1.2.1).2.1⟩
        exact Z.cross_pair hp hi dehn this.1.1 this.1.2 this.2.1 this.2.2 vw h h' f1 f2 hq
      arc_between := fun v w C z' k s t s' t' s₁ t₁ _ h' _ hk free c0 c1 c2 r0 r1 r2 l e n =>
        Z.arc_between hp hi dehn h' hk free c0 c1 c2 r0 r1 r2 l e n
      dehn := fun v w s t s' t' _ c0 c1 ss e no => K.dehn Z hp dehn hq sq c0 c1 ss e no
      disk := fun v C z h _ n => K.disk Z hp hi dehn tb hx hq sq cF lF h n }

/-- Every finite family of vertices of the disk graph has a drawing. The hypotheses from `ge` to
`um` are the facts about `S` and `M` stated in `Surface.lean`. -/
theorem pictures [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace S] [CompactSpace M] (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i ⊆ (𝓡∂ 3).boundary M) (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ range i})
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M) :
    HasPictures.{u} (diskGraph i) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := hi.t2Space
  exact pictures_of hi (general_position ge sa) mc bc bl tb
    ⟨essential_bounds hi hs hd hb ho sr ai co dehn tn, tb⟩ us um

/-- **Main theorem.** Let `M` be a compact 3-manifold and let `i` embed the closed surface `S` in
the boundary of `M`, as a union of components, for example a handlebody `M` with its boundary
surface. If the disk graph has a vertex, it is connected and all its geodesic triangles are
`1540000`-thin. The hypotheses from `ge` to `um` are the facts about `S` and `M` stated in
`Surface.lean`. -/
theorem uniformly_thin [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace S] [CompactSpace M] (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i ⊆ (𝓡∂ 3).boundary M) (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ range i})
    (ge : GenericDense S) (sa : SmoothApproximation S)
    (mc : MinimalCrossing S) (bc : BigonCriterion S)
    (bl : BigonLift S) (tb : TrivialBounds S) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M)
    (us : HasUniversalCover S) (um : HasUniversalCover M)
    [Nonempty (DiskVertex i)] :
    (diskGraph i).Connected ∧ ThinTriangles (diskGraph i) 1540000 := by
  have h := pictures hi hs hd hb ho ge sa mc bc bl tb sr ai co dehn tn us um
  exact ⟨connected_of_pictures h, thin_of_pictures h⟩

/-- **The disk graph is hyperbolic** in Gromov's sense, with a constant that does not depend on
`S` and `M`: the four-point inequality for all vertices. -/
theorem uniformly_hyperbolic [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace S] [CompactSpace M] (hi : IsEmbedding i) (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i ⊆ (𝓡∂ 3).boundary M) (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ range i})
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
  have : Nonempty (DiskVertex i) := ⟨w⟩
  obtain ⟨c, t⟩ := uniformly_thin hi hs hd hb ho ge sa mc bc bl tb sr ai co dehn tn us um
  exact four_point c t w x y z

end DiskGraphs
