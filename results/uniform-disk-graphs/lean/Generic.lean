/-
Copyright (c) 2026. Released under the Apache 2.0 license.

General position. A generic smooth system of closed curves is a regular system: it has finitely
many double points, and near each of them the curves are two crossing straight lines in a chart.
With the density of generic maps, every finite family of closed curves is homotopic to a regular
system.
-/
import Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace DiskGraphs

universe u

variable {S : Type u} [TopologicalSpace S]

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Two curves in the plane that cross transversely are the images of the axes under a local
homeomorphism. -/
theorem axes {a b : ℝ → E2} {v w : E2} (ha : HasStrictDerivAt a v 0) (hb : HasStrictDerivAt b w 0)
    (h0 : a 0 = b 0) (li : LinearIndependent ℝ ![v, w]) :
    ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) E2, (0, 0) ∈ ψ.source ∧ (∀ x, ψ (x, 0) = a x) ∧
      ∀ y, ψ (0, y) = b y := by
  let L : (ℝ × ℝ) →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have Li : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    have := LinearIndependent.pair_iff.1 li x y (by simpa [L] using h)
    exact Prod.ext this.1 this.2
  let e : (ℝ × ℝ) ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap Li (by simp)).toContinuousLinearEquiv
  let G : ℝ × ℝ → E2 := fun p => a p.1 + b p.2 - b 0
  have hG : HasStrictFDerivAt G (e : (ℝ × ℝ) →L[ℝ] E2) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => a p.1) _ ((0 : ℝ), (0 : ℝ)) :=
      HasStrictFDerivAt.comp (g := a) ((0 : ℝ), (0 : ℝ)) ha.hasStrictFDerivAt hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => b p.2) _ ((0 : ℝ), (0 : ℝ)) :=
      HasStrictFDerivAt.comp (g := b) ((0 : ℝ), (0 : ℝ)) hb.hasStrictFDerivAt hasStrictFDerivAt_snd
    refine ((h1.add h2).sub_const (b 0)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    have : (e : (ℝ × ℝ) →L[ℝ] E2) p = L p := rfl
    rw [this]
    simp [L]
  refine ⟨hG.toOpenPartialHomeomorph G, hG.mem_toOpenPartialHomeomorph_source, fun x => ?_,
    fun y => ?_⟩
  · simp [G]
  · simp [G, h0]

variable [ChartedSpace E2 S]

/-- A smooth curve in the preferred chart has a strict derivative, its velocity. -/
theorem Loop.Smooth.strict {f : Loop S} (hf : f.Smooth) (s : ℝ) :
    HasStrictDerivAt (fun x : ℝ => chartAt E2 (f s) (f ((s + x : ℝ) : UnitAddCircle)))
      (f.velocity s) 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => f t) s := hf s
  have h2 : ContDiffAt ℝ ∞ (fun x : ℝ => chartAt E2 (f s) (f (x : UnitAddCircle))) s := by
    have := (contMDiffAt_iff.1 h1).2
    simpa [Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using this
  have h3 := h2.hasStrictDerivAt (by simp)
  have h4 : deriv (fun x : ℝ => chartAt E2 (f s) (f (x : UnitAddCircle))) s = f.velocity s := by
    have := (h1.mdifferentiableAt (by simp)).mfderiv
    rw [Loop.velocity, this]
    simp [writtenInExtChartAt, Function.comp_def, fderivWithin_univ, chartAt_self_eq]
    rfl
  rw [h4] at h3
  have h5 : HasStrictDerivAt (fun x : ℝ => s + x) 1 0 := (hasStrictDerivAt_id 0).const_add s
  have := HasStrictDerivAt.scomp_of_eq (0 : ℝ) h3 h5 (by simp)
  simpa [Function.comp_def] using this

/-- The points of the circle near `s`. -/
def near (s ε : ℝ) : Set UnitAddCircle := (fun x : ℝ => ((s + x : ℝ) : UnitAddCircle)) '' Ioo (-ε) ε

theorem isOpen_near (s ε : ℝ) : IsOpen (near s ε) :=
  (QuotientAddGroup.isOpenMap_coe.comp (Homeomorph.addLeft s).isOpenMap) _ isOpen_Ioo

theorem mem_near {s ε : ℝ} (h : 0 < ε) : (s : UnitAddCircle) ∈ near s ε :=
  ⟨0, ⟨by linarith, h⟩, by simp⟩

/-- Near a transverse double point there is a chart in which the two branches are the axes. -/
theorem cross_chart {f g : Loop S} (hf : f.Smooth) (hg : g.Smooth) {s t : ℝ} (h : f s = g t)
    (li : LinearIndependent ℝ ![f.velocity s, g.velocity t]) :
    ∃ (ε : ℝ) (φ : OpenPartialHomeomorph S (ℝ × ℝ)), 0 < ε ∧ f s ∈ φ.source ∧ φ (f s) = 0 ∧
      ∀ Q ∈ φ.source, (Q ∈ f '' near s ε ↔ (φ Q).2 = 0) ∧ (Q ∈ g '' near t ε ↔ (φ Q).1 = 0) := by
  set c := chartAt E2 (f s) with hc
  have hb : HasStrictDerivAt (fun x : ℝ => c (g ((t + x : ℝ) : UnitAddCircle))) (g.velocity t) 0 := by
    have := hg.strict t
    rwa [← h] at this
  obtain ⟨ψ, h0, hx, hy⟩ := axes (hf.strict s) hb (by simp only [add_zero, h, hc]) li
  rw [← hc] at hx
  have cont : ∀ (k : Loop S) (r : ℝ), Continuous fun x : ℝ => k ((r + x : ℝ) : UnitAddCircle) :=
    fun k r => k.continuous.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id))
  have e1 : ∀ᶠ x : ℝ in 𝓝 0, f ((s + x : ℝ) : UnitAddCircle) ∈ c.source :=
    (cont f s).continuousAt.eventually_mem (c.open_source.mem_nhds (by simp [hc]))
  have e2 : ∀ᶠ x : ℝ in 𝓝 0, g ((t + x : ℝ) : UnitAddCircle) ∈ c.source :=
    (cont g t).continuousAt.eventually_mem (c.open_source.mem_nhds (by simp [hc, ← h]))
  have e3 : ∀ᶠ x : ℝ in 𝓝 0, (x, (0 : ℝ)) ∈ ψ.source :=
    (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))).continuousAt.eventually_mem
      (ψ.open_source.mem_nhds h0)
  have e4 : ∀ᶠ x : ℝ in 𝓝 0, ((0 : ℝ), x) ∈ ψ.source :=
    (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x)).continuousAt.eventually_mem
      (ψ.open_source.mem_nhds h0)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  have hε : ∀ x ∈ Ioo (-ε) ε, f ((s + x : ℝ) : UnitAddCircle) ∈ c.source ∧
      g ((t + x : ℝ) : UnitAddCircle) ∈ c.source ∧ (x, (0 : ℝ)) ∈ ψ.source ∧
      ((0 : ℝ), x) ∈ ψ.source := fun x hx => hε (by simpa [abs_lt] using hx)
  let φ := (c.trans ψ.symm).trans
    (OpenPartialHomeomorph.ofSet (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) (isOpen_Ioo.prod isOpen_Ioo))
  have src : ∀ Q, Q ∈ φ.source ↔ (Q ∈ c.source ∧ c Q ∈ ψ.target) ∧
      ψ.symm (c Q) ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := fun Q => by simp [φ]
  have val : ∀ Q, φ Q = ψ.symm (c Q) := fun Q => by simp [φ]
  have cf : c (f s) = ψ (0, 0) := by rw [hx]; simp
  have at0 : φ (f s) = 0 := by rw [val, cf, ψ.left_inv h0]; rfl
  refine ⟨ε, φ, ε0, ?_, at0, fun Q hQ => ?_⟩
  · rw [src, cf, ψ.left_inv h0]
    exact ⟨⟨by simp [hc], ψ.map_source h0⟩, by simp [ε0]⟩
  · obtain ⟨⟨q1, q2⟩, q3⟩ := (src Q).1 hQ
    rw [val]
    constructor
    · constructor
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        rw [← hx, ψ.left_inv (hε x hx').2.2.1]
      · intro z
        refine ⟨_, ⟨(ψ.symm (c Q)).1, q3.1, rfl⟩, ?_⟩
        refine c.injOn (hε _ q3.1).1 q1 ?_
        rw [← hx, ← z]
        exact ψ.right_inv q2
    · constructor
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        have := hy x
        rw [← this, ψ.left_inv (hε x hx').2.2.2]
      · intro z
        refine ⟨_, ⟨(ψ.symm (c Q)).2, q3.2, rfl⟩, ?_⟩
        refine c.injOn (hε _ q3.2).2.1 q1 ?_
        have := hy (ψ.symm (c Q)).2
        rw [← this, ← z]
        exact ψ.right_inv q2

/-- An immersed curve is injective near every point of the circle. -/
theorem locally_injective {f : Loop S} (hf : f.Smooth) {s : ℝ} (v : f.velocity s ≠ 0) :
    ∃ ε > 0, InjOn f (near s ε) := by
  obtain ⟨k, hk⟩ : ∃ k, f.velocity s k ≠ 0 := by
    by_contra! h
    exact v (by ext k; simpa using h k)
  have h1 : HasStrictDerivAt (fun x : ℝ => chartAt E2 (f s) (f ((s + x : ℝ) : UnitAddCircle)) k)
      (f.velocity s k) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasStrictFDerivAt.comp_hasStrictDerivAt 0 (hf.strict s)
  let H := (h1.hasStrictFDerivAt_equiv hk).toOpenPartialHomeomorph _
  have h0 : (0 : ℝ) ∈ H.source := (h1.hasStrictFDerivAt_equiv hk).mem_toOpenPartialHomeomorph_source
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 H.open_source 0 h0
  refine ⟨ε, ε0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  have : x = y := H.injOn (hε (by simpa [abs_lt] using hx)) (hε (by simpa [abs_lt] using hy))
    (by change chartAt E2 (f s) _ k = chartAt E2 (f s) _ k; exact congrArg (fun P => chartAt E2 (f s) P k) e)
  rw [this]

/-- **A generic system of closed curves is a regular system.** -/
theorem GenericSystem.regular [T2Space S] {n : ℕ} {γ : Fin n → Loop S} (G : GenericSystem γ) :
    RegularSystem γ := by
  let Γ : Fin n × UnitAddCircle → S := fun c => γ c.1 c.2
  have Γc : Continuous Γ := continuous_prod_of_discrete_left.2 fun i => (γ i).continuous
  have crossing : ∀ a b : Fin n × UnitAddCircle, a ≠ b → Γ a = Γ b →
      ∃ (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (I J : Set UnitAddCircle),
        Γ a ∈ φ.source ∧ φ (Γ a) = 0 ∧ IsOpen I ∧ a.2 ∈ I ∧ IsOpen J ∧ b.2 ∈ J ∧
        (∀ Q ∈ φ.source, (Q ∈ γ a.1 '' I ↔ (φ Q).2 = 0) ∧ (Q ∈ γ b.1 '' J ↔ (φ Q).1 = 0)) ∧
        ∀ c : Fin n × UnitAddCircle, Γ c ∈ φ.source →
          (c.1 = a.1 ∧ c.2 ∈ I) ∨ (c.1 = b.1 ∧ c.2 ∈ J) := by
    rintro ⟨i, s'⟩ ⟨j, t'⟩ ab e
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s'
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t'
    obtain ⟨ε, φ, ε0, h1, h2, h3⟩ := cross_chart (G.smooth i) (G.smooth j) e
      (G.transverse i j s t ab e)
    -- leave out the rest of the curves, a compact set that misses the double point
    let N : Set (Fin n × UnitAddCircle) := {i} ×ˢ near s ε ∪ {j} ×ˢ near t ε
    have No : IsOpen N := ((isOpen_discrete _).prod (isOpen_near s ε)).union
      ((isOpen_discrete _).prod (isOpen_near t ε))
    have K : IsClosed (Γ '' Nᶜ) := (No.isClosed_compl.isCompact.image Γc).isClosed
    have hK : γ i s ∉ Γ '' Nᶜ := by
      rintro ⟨c, hc, h⟩
      refine G.double (i, s) (j, t) c ab ?_ ?_ ⟨e, e.symm.trans h.symm⟩
      · rintro rfl
        exact hc (Or.inr ⟨rfl, mem_near ε0⟩)
      · rintro rfl
        exact hc (Or.inl ⟨rfl, mem_near ε0⟩)
    refine ⟨φ.restrOpen (Γ '' Nᶜ)ᶜ K.isOpen_compl, near s ε, near t ε, ⟨h1, hK⟩, h2,
      isOpen_near s ε, mem_near ε0, isOpen_near t ε, mem_near ε0, fun Q hQ => h3 Q hQ.1,
      fun c hc => ?_⟩
    have : c ∈ N := by
      by_contra h
      exact hc.2 ⟨c, h, rfl⟩
    exact this
  refine ⟨?_, G.double, crossing⟩
  -- no pair of parameters is a limit of double points
  by_contra inf
  obtain ⟨⟨a, b⟩, hq⟩ := Set.Infinite.exists_accPt_principal inf
  rw [accPt_iff_nhds] at hq
  by_cases e : Γ a = Γ b
  · by_cases ab : a = b
    · subst ab
      obtain ⟨i, s'⟩ := a
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s'
      obtain ⟨ε, ε0, inj⟩ := locally_injective (G.smooth i) (G.immersion i s)
      have U : {i} ×ˢ near s ε ∈ 𝓝 (i, (s : UnitAddCircle)) :=
        ((isOpen_discrete _).prod (isOpen_near s ε)).mem_nhds ⟨rfl, mem_near ε0⟩
      obtain ⟨⟨⟨k, x⟩, ⟨l, y⟩⟩, ⟨⟨⟨hk, hx⟩, ⟨hl, hy⟩⟩, ne, h⟩, -⟩ := hq _ (prod_mem_nhds U U)
      obtain rfl : k = i := hk
      obtain rfl : l = k := hl
      exact ne (Prod.ext rfl (inj hx hy h))
    · obtain ⟨φ, I, J, h1, h2, Io, aI, Jo, bJ, h3, -⟩ := crossing a b ab e
      obtain ⟨A, B, Ao, Bo, aA, bB, AB⟩ := t2_separation ab
      have Ua : A ∩ {a.1} ×ˢ I ∩ Γ ⁻¹' φ.source ∈ 𝓝 a :=
        ((Ao.inter ((isOpen_discrete _).prod Io)).inter (φ.open_source.preimage Γc)).mem_nhds
          ⟨⟨aA, rfl, aI⟩, h1⟩
      have Ub : B ∩ {b.1} ×ˢ J ∈ 𝓝 b :=
        (Bo.inter ((isOpen_discrete _).prod Jo)).mem_nhds ⟨bB, rfl, bJ⟩
      obtain ⟨⟨c, d⟩, ⟨⟨⟨⟨cA, c1, cI⟩, cs⟩, ⟨dB, d1, dJ⟩⟩, cd, h⟩, ne⟩ := hq _ (prod_mem_nhds Ua Ub)
      have cd : c ≠ d := cd
      have h : Γ c = Γ d := h
      have c1 : c.1 = a.1 := c1
      have d1 : d.1 = b.1 := d1
      have y0 : (φ (Γ c)).2 = 0 := (h3 _ cs).1.1 ⟨c.2, cI, by rw [← c1]⟩
      have x0 : (φ (Γ c)).1 = 0 := (h3 _ cs).2.1 ⟨d.2, dJ, by rw [← d1]; exact h.symm⟩
      have P : Γ c = Γ a := φ.injOn cs h1 (by rw [h2]; exact Prod.ext x0 y0)
      have ca : c = a := by
        by_contra ca
        refine G.double c a b ca ab ?_ ⟨P, e⟩
        rintro rfl
        exact disjoint_left.1 AB cA bB
      have db : d = b := by
        by_contra db
        refine G.double d b a db (Ne.symm ab) ?_ ⟨h.symm.trans (P.trans e), e.symm⟩
        rintro rfl
        exact disjoint_left.1 AB aA dB
      exact ne (by rw [ca, db])
  · have O : IsOpen {q : (Fin n × UnitAddCircle) × (Fin n × UnitAddCircle) | Γ q.1 ≠ Γ q.2} :=
      isOpen_ne_fun (Γc.comp continuous_fst) (Γc.comp continuous_snd)
    obtain ⟨q, ⟨h1, -, h2⟩, -⟩ := hq _ (O.mem_nhds e)
    exact h1 h2

/-- **General position.** Every finite family of closed curves is homotopic to a regular system. -/
theorem general_position [T2Space S] (ge : GenericDense S) (sa : SmoothApproximation S) :
    GeneralPosition S := by
  intro n f
  choose ap V Vo fV hV using fun i => sa (f i)
  choose h hU hs using fun i => ap i (V i) (Vo i) (fV i)
  obtain ⟨g, Gg, gU⟩ := ge n h V hs fun i => ⟨Vo i, hU i⟩
  exact ⟨g, Gg.regular, fun i => hV i (g i) (gU i) (Gg.smooth i)⟩

end DiskGraphs
