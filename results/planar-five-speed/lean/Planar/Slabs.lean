import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma

/-!
# From product slab estimates to every regular fiber (§2.1)

`Ω` is the open launch event in the enlarged set. The original event need only
be a subset. `μ` is launch volume. For each map `G`, the open set `R` is its
regular locus and `ν y` is a measure on launch space representing the coarea
measure on the regular part of the fiber at `y`. We estimate the intersection
with `R` so the choice of extension off `R` does not matter.

The geometric input is `CutoffCoarea`. In particular, the chart argument giving
continuity of the integrals of compact cutoffs is assumed, as is the coarea
formula with the correct density. There is no assumption of continuity of
fiber masses of open sets, or of a bound outside an exceptional set of levels.
For the intended application, supply the surface measure weighted by
the reciprocal of the normal Jacobian on each regular fiber. The identification
of this measure, the openness of the regular loci, and the chart and coarea
facts above are geometric inputs. The dynamics, openness of the launch event,
the slab estimates and the physical reversal laws are also inputs.

`SlabBound.full`, `SlabBound.energy`, `SlabBound.angularMomentum`, and
`SlabBound.joint` give separate bounds. Each fiber theorem needs only its own
coarea hypothesis and applies even at a level containing critical points,
with those points excluded. `allLevels` combines these bounds uniformly.
`SlabBound.reflect` and `SlabBound.union` can be used first for two-sided time.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace Planar.Slabs

variable {X Y : Type*} [MeasurableSpace X]

section Coarea

variable [TopologicalSpace X] [MeasurableSpace Y]

/-- The integral of a nonnegative cutoff over the fiber at `y`. -/
def fiberIntegral (ν : Y → Measure X) (f : X → ℝ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂ν y

/-- Coarea tested on the regular locus. Only nonnegative cutoffs bounded by one
are needed. The measure `m` is Lebesgue measure in the applications. -/
def CutoffCoarea [TopologicalSpace Y] (μ : Measure X) (G : X → Y)
    (R : Set X) (ν : Y → Measure X) (m : Measure Y) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ R →
    (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    Continuous (fiberIntegral ν f) ∧
    ∀ B : Set Y, MeasurableSet B →
      (∫⁻ y in B, fiberIntegral ν f y ∂m) =
        ∫⁻ x in G ⁻¹' B, ENNReal.ofReal (f x) ∂μ

end Coarea

section Shrinking

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [ProperSpace Z] {m : Measure Z} [IsLocallyFiniteMeasure m] [Measure.IsOpenPosMeasure m]

/-- Shrink balls at the specified level. A strict excess persists on a whole
ball and contradicts the integral estimate there. This also works for a
hypothetical infinite value of the integral at the center. -/
theorem shrink {A : Z → ℝ≥0∞} {C : ℝ≥0∞} (hA : Continuous A) (y : Z)
    (hb : ∀ r : ℝ, 0 < r →
      (∫⁻ z in Metric.ball y r, A z ∂m) ≤ C * m (Metric.ball y r)) :
    A y ≤ C := by
  by_contra! h
  obtain ⟨a, hCa, hay⟩ := exists_between h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hA.continuousAt (Ioi_mem_nhds hay))
  have hp : 0 < m (Metric.ball y r) :=
    Metric.isOpen_ball.measure_pos m ⟨y, Metric.mem_ball_self hr⟩
  have hf : m (Metric.ball y r) ≠ ∞ := measure_ball_lt_top.ne
  have hle : a * m (Metric.ball y r) ≤ C * m (Metric.ball y r) := by
    refine le_trans ?_ (hb r hr)
    rw [← setLIntegral_const]
    exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz =>
      (show a < A z from hsub hz).le
  exact (ENNReal.mul_lt_mul_left hp.ne' hf hCa).not_ge hle

end Shrinking

section Exhaustion

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X]

/-- An open set is exhausted from inside. No finiteness or regularity
assumption on the fiber measure is needed. -/
theorem exhaust {U : Set X} (hU : IsOpen U) {ρ : Measure X} {C : ℝ≥0∞}
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∫⁻ x, ENNReal.ofReal (f x) ∂ρ) ≤ C) :
    ρ U ≤ C := by
  have hK : ∀ K : Set X, IsCompact K → K ⊆ U → ρ K ≤ C := by
    intro K hk hku
    obtain ⟨f, hf, hfc, hfu, h01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hk hU hku
    refine le_trans ?_ (h f f.continuous hfc hfu h01)
    rw [← lintegral_indicator_one hk.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ K
    · simp [hx, hf hx]
    · simp [hx]
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let L : ℕ → Set X := fun n => Subtype.val '' (K n)
  have hL : Monotone L := fun _ _ hnm => image_mono (K.subset hnm)
  have heq : U = ⋃ n, L n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
      exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩
    · intro hx
      obtain ⟨n, z, _, rfl⟩ := mem_iUnion.mp hx
      exact z.property
  rw [heq, hL.measure_iUnion]
  exact iSup_le fun n => hK (L n) ((K.isCompact n).image continuous_subtype_val)
    (by rintro _ ⟨z, _, rfl⟩; exact z.property)

end Exhaustion

section Transfer

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X]
  {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [ProperSpace Z] {m : Measure Z} [IsLocallyFiniteMeasure m] [Measure.IsOpenPosMeasure m]

/-- Pass from bounds on all centered slabs to any one regular fiber. -/
theorem regularFiber {μ : Measure X} {G : X → Z} {R Ω E : Set X}
    {ν : Z → Measure X} {C : ℝ≥0∞} (hΩ : IsOpen Ω) (hE : E ⊆ Ω)
    (hR : IsOpen R) (hc : CutoffCoarea μ G R ν m)
    (hslab : ∀ y : Z, ∀ r : ℝ, 0 < r →
      μ (Ω ∩ G ⁻¹' Metric.ball y r) ≤ C * m (Metric.ball y r)) (y : Z) :
    ν y (E ∩ R) ≤ C := by
  refine (measure_mono (inter_subset_inter hE (Subset.refl R))).trans ?_
  apply exhaust (hΩ.inter hR)
  intro f hf hk hs h01
  obtain ⟨hcont, hcoa⟩ := hc f hf hk (hs.trans inter_subset_right) h01
  apply shrink (m := m) hcont y
  intro r hr
  rw [hcoa _ Metric.isOpen_ball.measurableSet]
  refine le_trans ?_ (hslab y r hr)
  rw [← Measure.restrict_apply hΩ.measurableSet, ← lintegral_indicator_one hΩ.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Ω
  · simpa [hx] using ENNReal.ofReal_le_ofReal (h01 x).2
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h).1
    simp [hx, hz]

end Transfer

section Slabs

variable {μ : Measure X} {H J : X → ℝ} {Ω E : Set X} {C : ℝ≥0∞}

/-- The hypothesis per slab, for nonempty bounded open intervals only.
By `Real.volume_Ioo` the two volumes are the two interval lengths. -/
def SlabBound (μ : Measure X) (Ω : Set X) (H J : X → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ a b c d : ℝ, a < b → c < d →
    μ (Ω ∩ (fun x => (H x, J x)) ⁻¹' (Ioo a b ×ˢ Ioo c d)) ≤
      C * volume (Ioo a b) * volume (Ioo c d)

/-- A volume-preserving reversal keeping energy fixed and negating angular
momentum reflects the second interval without changing its length. -/
theorem SlabBound.reflect (hs : SlabBound μ Ω H J C)
    {τ : X → X} (hτ : MeasurePreserving τ μ μ)
    (hH : ∀ x, H (τ x) = H x) (hJ : ∀ x, J (τ x) = -J x) :
    SlabBound μ (τ ⁻¹' Ω) H J C := by
  intro a b c d hab hcd
  have h := hs a b (-d) (-c) hab (neg_lt_neg hcd)
  have heq : volume (Ioo (-d) (-c)) = volume (Ioo c d) := by
    rw [Real.volume_Ioo, Real.volume_Ioo, neg_sub_neg]
  rw [heq] at h
  refine (measure_mono ?_).trans ((hτ.measure_preimage_le _).trans h)
  intro x hx
  refine ⟨hx.1, ?_, ?_⟩
  · change H (τ x) ∈ Ioo a b
    rw [hH]
    exact hx.2.1
  · change J (τ x) ∈ Ioo (-d) (-c)
    rw [hJ]
    exact ⟨neg_lt_neg hx.2.2.2, neg_lt_neg hx.2.2.1⟩

/-- Combine forward and backward launch estimates. The enclosing sets can
differ, for instance if the launch neighborhood also has to be reflected. -/
theorem SlabBound.union {Ω' : Set X} {C' : ℝ≥0∞} (hs : SlabBound μ Ω H J C)
    (hs' : SlabBound μ Ω' H J C') : SlabBound μ (Ω ∪ Ω') H J (C + C') := by
  intro a b c d hab hcd
  rw [union_inter_distrib_right, add_mul, add_mul]
  exact (measure_union_le _ _).trans (add_le_add (hs a b c d hab hcd) (hs' a b c d hab hcd))

theorem SlabBound.balls (hs : SlabBound μ Ω H J C)
    (h j : ℝ) {r s : ℝ} (hr : 0 < r) (hs' : 0 < s) :
    μ (Ω ∩ (fun x => (H x, J x)) ⁻¹' (Metric.ball h r ×ˢ Metric.ball j s)) ≤
      C * volume (Metric.ball h r) * volume (Metric.ball j s) := by
  rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  exact hs _ _ _ _ ((sub_lt_self h hr).trans (lt_add_of_pos_right h hr))
    ((sub_lt_self j hs').trans (lt_add_of_pos_right j hs'))

/-- Use both bounded ranges at launch. -/
theorem SlabBound.full (hs : SlabBound μ Ω H J C) (hE : E ⊆ Ω)
    {r s : ℝ} (hr : 0 < r) (hs' : 0 < s)
    (hH : MapsTo H Ω (Metric.ball 0 r)) (hJ : MapsTo J Ω (Metric.ball 0 s)) :
    μ E ≤ C * volume (Metric.ball (0 : ℝ) r) * volume (Metric.ball (0 : ℝ) s) := by
  refine le_trans (measure_mono ?_) (hs.balls 0 0 hr hs')
  exact fun _ hx => ⟨hE hx, hH (hE hx), hJ (hE hx)⟩

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X]

/-- Integrate out the angular momentum constraint. -/
theorem SlabBound.energy (hs : SlabBound μ Ω H J C) (hΩ : IsOpen Ω) (hE : E ⊆ Ω)
    {s : ℝ} (hs' : 0 < s) (hJ : MapsTo J Ω (Metric.ball 0 s))
    {R : Set X} {ν : ℝ → Measure X} (hR : IsOpen R)
    (hc : CutoffCoarea μ H R ν volume) (h : ℝ) :
    ν h (E ∩ R) ≤ C * volume (Metric.ball (0 : ℝ) s) := by
  refine regularFiber hΩ hE hR hc ?_ h
  intro y r hr
  rw [mul_right_comm]
  refine le_trans (measure_mono ?_) (hs.balls y 0 hr hs')
  exact fun _ hx => ⟨hx.1, hx.2, hJ hx.1⟩

/-- Integrate out the energy constraint. -/
theorem SlabBound.angularMomentum (hs : SlabBound μ Ω H J C) (hΩ : IsOpen Ω) (hE : E ⊆ Ω)
    {r : ℝ} (hr : 0 < r) (hH : MapsTo H Ω (Metric.ball 0 r))
    {R : Set X} {ν : ℝ → Measure X} (hR : IsOpen R)
    (hc : CutoffCoarea μ J R ν volume) (j : ℝ) :
    ν j (E ∩ R) ≤ C * volume (Metric.ball (0 : ℝ) r) := by
  refine regularFiber hΩ hE hR hc ?_ j
  intro y s hs'
  refine le_trans (measure_mono ?_) (hs.balls 0 y hr hs')
  exact fun _ hx => ⟨hx.1, hH hx.1, hx.2⟩

/-- Joint coarea uses the sup metric, whose balls are product slabs.
No bounded-range hypothesis is needed here. -/
theorem SlabBound.joint (hs : SlabBound μ Ω H J C) (hΩ : IsOpen Ω) (hE : E ⊆ Ω)
    {R : Set X} {ν : ℝ × ℝ → Measure X} (hR : IsOpen R)
    (hc : CutoffCoarea μ (fun x => (H x, J x)) R ν volume) (p : ℝ × ℝ) :
    ν p (E ∩ R) ≤ C := by
  refine regularFiber hΩ hE hR hc ?_ p
  rintro ⟨h, j⟩ r hr
  rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod, ← mul_assoc]
  exact hs.balls h j hr hr

end Slabs

section Uniform

omit [MeasurableSpace X] in
private theorem boundedRange [TopologicalSpace X] {L : Set X} (hL : IsCompact L)
    {G : X → ℝ} (hG : Continuous G) :
    ∃ r : ℝ, 0 < r ∧ MapsTo G L (Metric.ball 0 r) := by
  obtain ⟨r, hr⟩ := (hL.image hG).isBounded.subset_ball 0
  obtain ⟨s, hs⟩ := exists_gt (max 0 r)
  refine ⟨s, (le_max_left _ _).trans_lt hs, fun x hx => ?_⟩
  exact Metric.ball_subset_ball ((le_max_right _ _).trans hs.le) (hr ⟨x, hx, rfl⟩)

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X]

/-- Choose the relatively compact enlargement and a common finite multiplier
before the launch event and the slab constant are specified. In particular,
if the slab constant depends on a speed threshold, the same dependence works
on the compact set for all four measures, uniformly in the levels. -/
theorem allLevels {K : Set X} (hK : IsCompact K) {H J : X → ℝ}
    (hH : Continuous H) (hJ : Continuous J)
    {μ : Measure X} {RH RJ RHJ : Set X} {νH νJ : ℝ → Measure X}
    {νHJ : ℝ × ℝ → Measure X}
    (oH : IsOpen RH) (oJ : IsOpen RJ) (oHJ : IsOpen RHJ)
    (cH : CutoffCoarea μ H RH νH volume)
    (cJ : CutoffCoarea μ J RJ νJ volume)
    (cHJ : CutoffCoarea μ (fun x => (H x, J x)) RHJ νHJ volume) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧
      ∃ D : ℝ≥0∞, 1 ≤ D ∧ D < ∞ ∧
        ∀ (A : Set X) (C : ℝ≥0∞), IsOpen A → SlabBound μ (A ∩ V) H J C →
          μ (A ∩ K) ≤ C * D ∧
          (∀ h, νH h ((A ∩ K) ∩ RH) ≤ C * D) ∧
          (∀ j, νJ j ((A ∩ K) ∩ RJ) ≤ C * D) ∧
          (∀ p, νHJ p ((A ∩ K) ∩ RHJ) ≤ C * D) := by
  obtain ⟨V, oV, hKV, _, hV⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  obtain ⟨r, hr, hrH⟩ := boundedRange hV hH
  obtain ⟨s, hs, hsJ⟩ := boundedRange hV hJ
  let a := volume (Metric.ball (0 : ℝ) r)
  let b := volume (Metric.ball (0 : ℝ) s)
  have ha : a < ∞ := measure_ball_lt_top
  have hb : b < ∞ := measure_ball_lt_top
  let D := max (max 1 a) (max b (a * b))
  have h1 : 1 ≤ D := (le_max_left 1 a).trans (le_max_left _ _)
  have hfin : D < ∞ :=
    max_lt (max_lt ENNReal.one_lt_top ha) (max_lt hb (ENNReal.mul_lt_top ha hb))
  refine ⟨V, oV, hKV, hV, D, h1, hfin, ?_⟩
  intro A C hA hslab
  have ho := hA.inter oV
  have hsub : A ∩ K ⊆ A ∩ V := inter_subset_inter (Subset.refl A) hKV
  have hAV : A ∩ V ⊆ closure V := inter_subset_right.trans subset_closure
  have hHr := hrH.mono_left hAV
  have hJs := hsJ.mono_left hAV
  refine ⟨(hslab.full hsub hr hs hHr hJs).trans ?_, fun h =>
    (hslab.energy ho hsub hs hJs oH cH h).trans ?_, fun j =>
    (hslab.angularMomentum ho hsub hr hHr oJ cJ j).trans ?_, fun p =>
    (hslab.joint ho hsub oHJ cHJ p).trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_right ((le_max_right b (a * b)).trans (le_max_right _ _)) C
  · exact mul_le_mul_right ((le_max_left b (a * b)).trans (le_max_right _ _)) C
  · exact mul_le_mul_right ((le_max_right 1 a).trans (le_max_left _ _)) C
  · simpa only [mul_one] using mul_le_mul_right h1 C

end Uniform

end Planar.Slabs
