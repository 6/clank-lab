import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A section swept backwards (section 2.1)

Volumes of images are outer measures. Several times or several parameters can give
the same point. The one-sided change-of-variables theorem is
`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`.

The ambient coordinates are ℝ × V with product Lebesgue measure. In the
domain the first coordinate is elapsed time, and in the target it is a
phase coordinate. Flux is the integral of the absolute determinant with
first column minus the forward velocity. This counts parameter multiplicity.

* `sweep_le_flux` applies to C¹ parametrizations and continuous velocities.
  `sweep_le_of_frame_le` allows derivatives only at used points and a
  measurable flux majorant.
* `FlowAt.of_orbit` obtains the time column and spatial determinant bound
  from a strict joint derivative, the local flow law along a differentiable
  orbit, and nonincrease of volumes of small balls under the fixed-time map.
* `volume_sweep_tangent` and `sweep_circle_le_circumference` are consequences.

For an application one must supply these local flow facts, section charts,
a measurable set of admissible time-parameter pairs whose image covers the
launches, and the relevant flux estimates. Conservation laws or slab
restrictions can enter through this family. The file does not verify any
particular equations of motion, simultaneous-hit geometry, or passage to a
coarea level.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section
open Filter

namespace Planar.Sweep

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Upper bound with arbitrary multiplicity, even for derivatives relative to the domain. -/
theorem volume_image_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hD : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(D x).det| ∂μ :=
  MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv μ hs hD

/-- In particular one may take a C¹ map on Euclidean space and a compact set
(using `IsCompact.measurableSet`), or any Borel domain. -/
theorem volume_image_le_of_contDiff (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} (hs : MeasurableSet s) (hf : ContDiff ℝ 1 f) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ :=
  volume_image_le μ hs fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt

/-- The compact-domain version on ℝⁿ with ordinary product volume. -/
theorem volume_image_le_compact {n : ℕ} {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hs : IsCompact s) (hf : ContDiff ℝ 1 f) :
    volume (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| :=
  volume_image_le_of_contDiff volume hs.measurableSet hf

end Jacobian

section Rectangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)]

/-- The set of allowed time-parameter pairs can be smaller than a rectangle.
This accommodates stopping times and incomplete flows. -/
theorem sweep_le_of_det_le {T : ℝ} {s : Set V} {U : Set (ℝ × V)}
    {F : ℝ × V → ℝ × V} {D : ℝ × V → (ℝ × V) →L[ℝ] (ℝ × V)}
    {g : V → ℝ≥0∞}
    (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 T ×ˢ s)
    (hD : ∀ p ∈ U, HasFDerivWithinAt F (D p) U p)
    (hg : Measurable g) (hbound : ∀ p ∈ U, ENNReal.ofReal |(D p).det| ≤ g p.2) :
    volume (F '' U) ≤ ENNReal.ofReal T * ∫⁻ y in s, g y := by
  let : (volume : Measure (ℝ × V)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  calc
    _ ≤ ∫⁻ p in U, ENNReal.ofReal |(D p).det| := volume_image_le volume hU hD
    _ ≤ ∫⁻ p in U, g p.2 := setLIntegral_mono' hU hbound
    _ ≤ ∫⁻ p in Icc (0 : ℝ) T ×ˢ s, g p.2 := lintegral_mono_set hsub
    _ = _ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod (fun p : ℝ × V => g p.2)
        (hg.comp measurable_snd).aemeasurable]
      simp [Real.volume_Icc, mul_comm]

end Rectangle

section Section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Flow from a parametrized section, with positive elapsed time going backwards. -/
def sweep (back : ℝ → ℝ × V → ℝ × V) (c : V → ℝ × V) (p : ℝ × V) : ℝ × V :=
  back p.1 (c p.2)

/-- First column minus velocity, remaining columns the section differential. -/
def frame (v : ℝ × V) (C : V →L[ℝ] (ℝ × V)) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  C.comp (ContinuousLinearMap.snd ℝ ℝ V) -
    (ContinuousLinearMap.fst ℝ ℝ V).smulRight v

@[simp] theorem frame_apply (v : ℝ × V) (C : V →L[ℝ] (ℝ × V)) (p : ℝ × V) :
    frame v C p = C p.2 - p.1 • v := rfl

/-- Spatial part of the joint derivative of the backward flow. -/
def spatial (B : (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  B.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × V))

/-- Moving the starting point forward while increasing the backward time
cancels to first order. The identity can be checked using a local orbit. -/
theorem time_column {back : ℝ → ℝ × V → ℝ × V} {t : ℝ} {x v : ℝ × V}
    {B : (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)} {γ : ℝ → ℝ × V}
    (hB : HasFDerivAt (Function.uncurry back) B (t, x))
    (hγ : HasDerivAt γ v 0) (hzero : γ 0 = x)
    (hlaw : ∀ᶠ u in 𝓝 (0 : ℝ), back (t + u) (γ u) = back t x) :
    B (1, v) = 0 := by
  have hcurve : HasDerivAt (fun u => (t + u, γ u)) (1, v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t).prodMk hγ
  have h := hB
  rw [← hzero, ← add_zero t] at h
  have hc : HasDerivAt (fun u => back (t + u) (γ u)) (B (1, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun u => (t + u, γ u)) 0 h hcurve
  exact (hc.congr_of_eventuallyEq (Filter.EventuallyEq.symm hlaw)).unique
    (hasDerivAt_const (0 : ℝ) (back t x))

/-- Chain rule and the time column identity factor the derivative into
the spatial flow derivative and the section frame. -/
theorem hasFDerivAt_sweep {back : ℝ → ℝ × V → ℝ × V} {c : V → ℝ × V}
    {p : ℝ × V} {v : ℝ × V} {C : V →L[ℝ] (ℝ × V)}
    {B : (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)}
    (hc : HasFDerivAt c C p.2)
    (hB : HasFDerivAt (Function.uncurry back) B (p.1, c p.2))
    (hv : B (1, v) = 0) :
    HasFDerivAt (sweep back c) ((spatial B).comp (frame v C)) p := by
  have hpair := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hc.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have heq : B.comp ((ContinuousLinearMap.fst ℝ ℝ V).prod
      (C.comp (ContinuousLinearMap.snd ℝ ℝ V))) = (spatial B).comp (frame v C) := by
    apply ContinuousLinearMap.ext
    intro q
    change B (q.1, C q.2) = B (0, C q.2 - q.1 • v)
    have hsplit : ((0 : ℝ), C q.2 - q.1 • v) =
        (q.1, C q.2) - q.1 • ((1 : ℝ), v) := by simp [Prod.mk_sub_mk, Prod.smul_mk]
    rw [hsplit, map_sub, map_smul, hv, smul_zero, sub_zero]
  rw [← heq]
  exact hB.comp p hpair

/-- Pointwise hypotheses used along the section. `v` is the forward velocity
at `x`, and `back t x` is the backward flow at elapsed time `t`. -/
structure FlowAt (back : ℝ → ℝ × V → ℝ × V) (t : ℝ) (x v : ℝ × V)
    (B : (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)) : Prop where
  deriv : HasFDerivAt (Function.uncurry back) B (t, x)
  cancel : B (1, v) = 0
  volume_bound : |(spatial B).det| ≤ 1

end Section

/-- Local volume preservation suffices for the one-sided determinant bound.
Only images of sufficiently small balls are tested. -/
theorem abs_det_le_one_of_small_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {A : E →L[ℝ] E} {x : E} (hf : HasStrictFDerivAt f A x)
    (hvol : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (f '' Metric.ball x r) ≤ μ (Metric.ball x r)) :
    |A.det| ≤ 1 := by
  by_contra! h
  obtain ⟨m, hm, hdet⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (ENNReal.one_lt_ofReal.mpr h)
  obtain ⟨δ, hδ, hlow⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin)
    (MeasureTheory.mul_le_addHaar_image_of_lt_det μ A hdet)).exists
  obtain ⟨s, hs, happrox⟩ := hf.approximates_deriv_on_nhds (Or.inr (show 0 < δ from hδ))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hr, hrε, hv⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin)
    (((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).and hvol)).exists
  have hb := hlow (Metric.ball x r) f
    (happrox.mono_set ((Metric.ball_subset_ball (le_of_lt hrε)).trans hball))
  apply hm.not_ge
  apply (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ x (show 0 < r from hr)).ne'
    measure_ball_lt_top.ne).mp
  rw [one_mul]
  exact hb.trans hv

section Flux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]
  {back : ℝ → ℝ × V → ℝ × V} {c : V → ℝ × V}

/-- Sufficient local dynamical assumptions. A strict joint derivative (for
example from C¹ regularity), a local forward orbit, and volume control. -/
theorem FlowAt.of_orbit {t : ℝ} {x v : ℝ × V}
    {B : (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)} {γ : ℝ → ℝ × V}
    (hB : HasStrictFDerivAt (Function.uncurry back) B (t, x))
    (hγ : HasDerivAt γ v 0) (hzero : γ 0 = x)
    (hlaw : ∀ᶠ u in 𝓝 (0 : ℝ), back (t + u) (γ u) = back t x)
    (hvol : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (back t '' Metric.ball x r) ≤ volume (Metric.ball x r)) :
    FlowAt back t x v B := by
  let : (volume : Measure (ℝ × V)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨hB.hasFDerivAt, time_column hB.hasFDerivAt hγ hzero hlaw,
    abs_det_le_one_of_small_balls volume ?_ hvol⟩
  have hpair := (hasStrictFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasStrictFDerivAt_id x)
  exact hB.comp x hpair

variable {T : ℝ} {s : Set V} {U : Set (ℝ × V)}
  {v : V → ℝ × V} {C : V → V →L[ℝ] (ℝ × V)}
  {B : ℝ × V → (ℝ × (ℝ × V)) →L[ℝ] (ℝ × V)}

/-- General section estimate. The measurable majorant need only dominate
the flux density at parameters actually used. The flow need only exist
locally around the relevant time-point pairs. -/
theorem sweep_le_of_frame_le {g : V → ℝ≥0∞}
    (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 T ×ˢ s)
    (hc : ∀ p ∈ U, HasFDerivAt c (C p.2) p.2)
    (hb : ∀ p ∈ U, FlowAt back p.1 (c p.2) (v p.2) (B p))
    (hg : Measurable g)
    (hbound : ∀ p ∈ U, ENNReal.ofReal |(frame (v p.2) (C p.2)).det| ≤ g p.2) :
    volume (sweep back c '' U) ≤ ENNReal.ofReal T * ∫⁻ y in s, g y := by
  refine sweep_le_of_det_le (D := fun p => (spatial (B p)).comp (frame (v p.2) (C p.2)))
    hU hsub (fun p hp => (hasFDerivAt_sweep (hc p hp) (hb p hp).deriv
      (hb p hp).cancel).hasFDerivWithinAt) hg ?_
  intro p hp
  apply le_trans _ (hbound p hp)
  apply ENNReal.ofReal_le_ofReal
  change |LinearMap.det ((spatial (B p)).toLinearMap.comp
    (frame (v p.2) (C p.2)).toLinearMap)| ≤ _
  rw [LinearMap.det_comp, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb p hp).volume_bound

/-- The section flux in the given parametrization, counting overlaps.
The section coordinates include any variables left free at a crossing. -/
def flux (s : Set V) (c v : V → ℝ × V) : ℝ≥0∞ :=
  ∫⁻ y in s, ENNReal.ofReal |(frame (v y) (fderiv ℝ c y)).det|

/-- Section 2.1. The sweep has volume at most elapsed time times absolute
flux. Neither the section nor its sweep is required to be injective. -/
theorem sweep_le_flux
    (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 T ×ˢ s)
    (hc : ContDiff ℝ 1 c) (hv : Continuous v)
    (hb : ∀ p ∈ U, FlowAt back p.1 (c p.2) (v p.2) (B p)) :
    volume (sweep back c '' U) ≤ ENNReal.ofReal T * flux s c v := by
  refine sweep_le_of_frame_le (C := fderiv ℝ c)
    (g := fun y => ENNReal.ofReal |(frame (v y) (fderiv ℝ c y)).det|)
    hU hsub (fun p _ => (hc.differentiable one_ne_zero p.2).hasFDerivAt)
    hb ?_ (fun _ _ => le_rfl)
  have hframe : Continuous (fun y => frame (v y) (fderiv ℝ c y)) :=
    ((hc.continuous_fderiv one_ne_zero).clm_comp continuous_const).sub
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × V) (ℝ × V))
        (ContinuousLinearMap.fst ℝ ℝ V)).continuous.comp hv)
  exact (ENNReal.continuous_ofReal.comp
    (ContinuousLinearMap.continuous_det.comp hframe).abs).measurable

/-- Direct version for a local backward flow. At each admissible pair we
require a local forward orbit with the specified velocity. Its composition
with backward time `t + u` is constant for small signed `u`. Only volumes
of images of small balls under `back t` are needed. -/
theorem sweep_le_flux_of_orbit
    (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 T ×ˢ s)
    (hc : ContDiff ℝ 1 c) (hv : Continuous v)
    (hB : ∀ p ∈ U, HasStrictFDerivAt (Function.uncurry back) (B p) (p.1, c p.2))
    (horbit : ∀ p ∈ U, ∃ γ : ℝ → ℝ × V, HasDerivAt γ (v p.2) 0 ∧ γ 0 = c p.2 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), back (p.1 + u) (γ u) = back p.1 (c p.2))
    (hvol : ∀ p ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (back p.1 '' Metric.ball (c p.2) r) ≤ volume (Metric.ball (c p.2) r)) :
    volume (sweep back c '' U) ≤ ENNReal.ofReal T * flux s c v := by
  apply sweep_le_flux (B := B) hU hsub hc hv
  intro p hp
  obtain ⟨γ, hγ, hzero, hlaw⟩ := horbit p hp
  exact FlowAt.of_orbit (hB p hp) hγ hzero hlaw (hvol p hp)

/-- Tangencies have null sweep, even for a nonmeasurable family of hits.
The velocity is required to belong to the range of the section derivative. -/
theorem volume_sweep_tangent
    (hc : ∀ p ∈ U, HasFDerivAt c (C p.2) p.2)
    (hb : ∀ p ∈ U, FlowAt back p.1 (c p.2) (v p.2) (B p))
    (ht : ∀ p ∈ U, ∃ w, C p.2 w = v p.2) :
    volume (sweep back c '' U) = 0 := by
  let : (volume : Measure (ℝ × V)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun p => (spatial (B p)).comp (frame (v p.2) (C p.2)))
    (fun p hp => (hasFDerivAt_sweep (hc p hp) (hb p hp).deriv
      (hb p hp).cancel).hasFDerivWithinAt)
  intro p hp
  obtain ⟨w, hw⟩ := ht p hp
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  rw [Submodule.ne_bot_iff]
  refine ⟨(1, w), LinearMap.mem_ker.mpr ?_, by simp⟩
  change spatial (B p) (frame (v p.2) (C p.2) (1, w)) = 0
  simp [hw]

end Flux

section Circle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Block triangular determinant, with the free coordinates unchanged. -/
private theorem det_free {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    (L : W × V →ₗ[ℝ] W × V) (h : ∀ z, L (0, z) = (0, z)) :
    L.det = ((LinearMap.fst ℝ W V).comp (L.comp (LinearMap.inl ℝ W V))).det := by
  classical
  let b := Module.finBasis ℝ W
  let d := Module.finBasis ℝ V
  let A := (LinearMap.fst ℝ W V).comp (L.comp (LinearMap.inl ℝ W V))
  let D := (LinearMap.snd ℝ W V).comp (L.comp (LinearMap.inl ℝ W V))
  have he : LinearMap.toMatrix (b.prod d) (b.prod d) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b d D)
        (LinearMap.toMatrix d d LinearMap.id) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, A, D, h]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod d), he, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, mul_one]

/-- A planar position of fixed radius, with arbitrary additional coordinates. -/
def circle (R : ℝ) (y : ℝ × V) : ℝ × (ℝ × V) :=
  (R * Real.cos y.1, R * Real.sin y.1, y.2)

private def circleD (R θ : ℝ) : (ℝ × V) →L[ℝ] (ℝ × (ℝ × V)) :=
  let a := ContinuousLinearMap.fst ℝ ℝ V
  (R • (-Real.sin θ • a)).prod
    ((R • (Real.cos θ • a)).prod (ContinuousLinearMap.snd ℝ ℝ V))

private theorem hasFDerivAt_circle (R : ℝ) (y : ℝ × V) :
    HasFDerivAt (circle R) (circleD R y.1) y := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  exact (hf.cos.const_smul R).prodMk
    ((hf.sin.const_smul R).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))

/-- Signed speed in the unit radial direction. -/
def radial (θ : ℝ) (v : ℝ × (ℝ × V)) : ℝ :=
  Real.cos θ * v.1 + Real.sin θ * v.2.1

/-- In circle coordinates the absolute flux element is radius times
absolute radial speed, with respect to angle and the other coordinates. -/
theorem det_circle [FiniteDimensional ℝ V] (R : ℝ) (y : ℝ × V) (v : ℝ × (ℝ × V)) :
    (frame v (fderiv ℝ (circle R) y)).det = -(R * radial y.1 v) := by
  rw [(hasFDerivAt_circle R y).fderiv]
  let L := (frame v (circleD R y.1)).toLinearMap
  let e := (LinearEquiv.prodAssoc ℝ ℝ ℝ V).symm
  let M := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have hM (a b : ℝ) (z : V) :
      M ((a, b), z) =
      ((R * (-Real.sin y.1 * b) - a * v.1, R * (Real.cos y.1 * b) - a * v.2.1),
        z - a • v.2.2) := rfl
  have hfree (z : V) : M (0, z) = (0, z) := by
    change M ((0, 0), z) = ((0, 0), z)
    simp [hM]
  change L.det = _
  rw [← LinearMap.det_conj L e, det_free M hfree,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, hM, radial]
  ring

variable [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    {R T : ℝ} {s : Set (ℝ × V)} {U : Set (ℝ × (ℝ × V))}
    {back : ℝ → ℝ × (ℝ × V) → ℝ × (ℝ × V)}
    {v : ℝ × V → ℝ × (ℝ × V)}
    {B : ℝ × (ℝ × V) → (ℝ × (ℝ × (ℝ × V))) →L[ℝ] (ℝ × (ℝ × V))}

/-- A majorant for absolute radial speed can depend on angle and the other
coordinates. No velocity bound away from the allowed pairs is used. -/
theorem sweep_circle_le {g : ℝ × V → ℝ≥0∞}
    (hR : 0 ≤ R) (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 T ×ˢ s)
    (hb : ∀ p ∈ U, FlowAt back p.1 (circle R p.2) (v p.2) (B p))
    (hg : Measurable g)
    (hv : ∀ p ∈ U, ENNReal.ofReal |radial p.2.1 (v p.2)| ≤ g p.2) :
    volume (sweep back (circle R) '' U) ≤
      ENNReal.ofReal T * (ENNReal.ofReal R * ∫⁻ y in s, g y) := by
  let : (volume : Measure (ℝ × V)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← lintegral_const_mul _ hg]
  refine sweep_le_of_frame_le (C := fderiv ℝ (circle R))
    hU hsub ?_ hb (measurable_const.mul hg) ?_
  · intro p _
    rw [(hasFDerivAt_circle R p.2).fderiv]
    exact hasFDerivAt_circle R p.2
  · intro p hp
    rw [det_circle, abs_neg, abs_mul, abs_of_nonneg hR, ENNReal.ofReal_mul hR]
    exact mul_le_mul_right (hv p hp) _

/-- For a full turn and an angle-independent speed bound, the factor is
the circumference. Angles 0 and 2π may both be included. -/
theorem sweep_circle_le_circumference {S : Set V} {g : V → ℝ≥0∞}
    (hR : 0 ≤ R) (hU : MeasurableSet U)
    (hsub : U ⊆ Icc 0 T ×ˢ (Icc 0 (2 * Real.pi) ×ˢ S))
    (hb : ∀ p ∈ U, FlowAt back p.1 (circle R p.2) (v p.2) (B p))
    (hg : Measurable g)
    (hv : ∀ p ∈ U, ENNReal.ofReal |radial p.2.1 (v p.2)| ≤ g p.2.2) :
    volume (sweep back (circle R) '' U) ≤
      ENNReal.ofReal T * (ENNReal.ofReal (2 * Real.pi * R) * ∫⁻ z in S, g z) := by
  refine (sweep_circle_le (g := fun y => g y.2) hR hU hsub hb
    (hg.comp measurable_snd) hv).trans_eq ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun y : ℝ × V => g y.2)
    (hg.comp measurable_snd).aemeasurable, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  simp [Real.volume_Icc, mul_assoc, mul_left_comm, mul_comm]

end Circle

end Planar.Sweep
end
