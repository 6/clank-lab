import Planar.Audit

/-! Conditional version of Theorem 1. The assumptions on the sections,
open sets and coarea data are proved by hand. For the differential equations
and the centered coordinates see Planar/Reduction.lean, through 'burst'.
The three measures on levels below are parameters, with the continuity and
integration properties in Planar/Slabs.lean. -/
set_option autoImplicit false
open MeasureTheory Set Filter Planar
open scoped ENNReal

example (S : System) (K' : Launch S) (D : Sections) (E : Early) (G : Grid)
    (cover : ∀ᶠ W : ℝ in atTop, ∀ B : Box, event S K' W B ⊆
      (D.early W B ∪ D.first W B) ∪ D.wide W B)
    (early : EarlyInputs S D E) (first : Charge D D.first (fun V => cost S V 1))
    (wide : WideInputs S D G)
    (K : Launch S) {U : Set Phase}
    (hu : K.K ⊆ U) (hk : U ⊆ K'.K) (ho : ∀ W, IsOpen (launches S U W))
    {R : ℝ} (hr : 0 < R)
    (hH : MapsTo (energy S) U (Metric.ball 0 R))
    (hJ : MapsTo (angular S) U (Metric.ball 0 R))
    {RH RJ RHJ : Set Phase} {νH νJ : ℝ → Measure Phase}
    {νHJ : ℝ × ℝ → Measure Phase}
    (oH : IsOpen RH) (oJ : IsOpen RJ) (oHJ : IsOpen RHJ)
    (cH : Slabs.CutoffCoarea volume (energy S) RH νH volume)
    (cJ : Slabs.CutoffCoarea volume (angular S) RJ νJ volume)
    (cHJ : Slabs.CutoffCoarea volume (fun p => (energy S p, angular S p)) RHJ νHJ volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop,
      let c := ENNReal.ofReal (C * W ^ (-(1 - S.α) / 36))
      let E := launches S K.K W
      let b := volume (Metric.ball (0 : ℝ) R)
      volume E ≤ c * b * b ∧
      (∀ h, νH h (E ∩ RH) ≤ c * b) ∧
      (∀ j, νJ j (E ∩ RJ) ≤ c * b) ∧
      ∀ p, νHJ p (E ∩ RHJ) ≤ c :=
  (slab_of_sections S D E K' G cover early first wide).levels K hu hk ho hr hH hJ
    oH oJ oHJ cH cJ cHJ

example (x : Five) : separated x ↔ Function.Injective x := Iff.rfl
example (x : Plane) : radius x = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := rfl

/-- info: 'Planar.slab_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.slab_of_sections

/-- info: 'Planar.Binary.profile_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Binary.profile_density

/-- info: 'Planar.Strips.product_area_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Strips.product_area_Icc

/-- info: 'Planar.Line.integral_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Line.integral_neg_le

/-- info: 'Planar.Line.integral_neg_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Line.integral_neg_one_sub_le

/-- info: 'Planar.Impact.bootstrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Impact.bootstrap

/-- info: 'Planar.Impact.sibling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Impact.sibling_le

/-- info: 'Planar.Deflection.self_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Deflection.self_bounds

/-- info: 'Planar.Deflection.cross_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Deflection.cross_bounds

/-- info: 'Planar.radius_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.radius_count

/-- info: 'Planar.radius_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.radius_bin

/-- info: 'Planar.Direction.position_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Direction.position_bound

/-- info: 'Planar.burst_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.burst_conserved

/-- info: 'Planar.Energy.fderiv_U_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Energy.fderiv_U_apply

/-- info: 'Planar.Shear.shiftedShear_on_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Shear.shiftedShear_on_slab

/-- info: 'Planar.Shear.edge_error_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Shear.edge_error_of_test

/-- info: 'Planar.Shear.coeff_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Shear.coeff_inverse

/-- info: 'Planar.Slabs.allLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Slabs.allLevels

/-- info: 'Planar.Sweep.sweep_le_flux_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Sweep.sweep_le_flux_of_orbit

/-- info: 'Planar.Sweep.sweep_circle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Sweep.sweep_circle_le

/-- info: 'Planar.Sweep.volume_sweep_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Sweep.volume_sweep_tangent

/-- info: 'Planar.Claim.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Claim.levels

/-- info: 'Planar.Sites.separated_sites_unforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Sites.separated_sites_unforced

/-- info: 'Planar.burst_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.burst_short

/-- info: 'Planar.Shear.edgeAngular_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Shear.edgeAngular_longitudinal

/-- info: 'Planar.Shear.centered_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Shear.centered_angular

/-- info: 'Planar.Impact.spin_of_impulses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Planar.Impact.spin_of_impulses
