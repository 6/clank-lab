import Scottish115.Reduction
import Scottish115.Initial
import Scottish115.Stability
import Scottish115.Iteration
import Scottish115.Geometry
import Scottish115.Fibres
import Scottish115.Finish

/-! Two-sided minimal homeomorphisms in dimension three, with and without a puncture. -/

namespace Scottish115

theorem main_of_prepare (geometry : Prepare) : Claim :=
  main_of_inputs ⟨initial, geometry, stability, iteration⟩

theorem main_of_long_tubes (geometry : LongTubes) : Claim :=
  main_of_prepare (prepare_of_long_tubes geometry)

theorem main_of_geometry (fibres : FibreMotion) (tubes : ThinTubes) : Claim :=
  main_of_long_tubes (long_tubes_of_geometry fibres tubes)

theorem main_of_thin_tubes (tubes : ThinTubes) : Claim :=
  main_of_geometry Hopf.fibres tubes

/-- The compact form allows two prescribed marks to coincide. -/
theorem sphere : SphereClaim :=
  iteration initial (step_of_prepare
    (prepare_of_long_tubes (long_tubes_of_geometry Hopf.fibres thin_tubes)) stability)

/-- The two-mark construction extends over the finite puncture. -/
theorem fixed_origin : Extension := (ambient_of_sphere sphere).2

/-- Both existence statements in dimension three. -/
theorem scottish115 : Claim := main_of_thin_tubes thin_tubes

/--
info: 'Scottish115.sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sphere

/--
info: 'Scottish115.fixed_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_origin

/--
info: 'Scottish115.scottish115' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scottish115

/--
info: 'Scottish115.thin_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thin_tubes

/--
info: 'Scottish115.main_of_thin_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_of_thin_tubes

/--
info: 'Scottish115.Hopf.fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hopf.fibres

/--
info: 'Scottish115.main_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_of_geometry

/--
info: 'Scottish115.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_of_inputs

/--
info: 'Scottish115.main_of_long_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_of_long_tubes

end Scottish115
