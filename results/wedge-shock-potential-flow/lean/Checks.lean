import Challenge

/-! # Checks

Every final statement rests on `propext`, `Classical.choice` and `Quot.sound` only, and no module of this package declares an
axiom: the published theorems that are used are hypotheses, visible in the statements. The build of this file fails
otherwise. -/

open Lean in
/-- The axioms declared in the modules of this package. -/
def ownAxioms : CoreM (List Name) := do
  let env ← getEnv
  let ours := [`WedgeShock, `DetachedShock, `MachBound, `CriticalAngle, `Challenge]
  let mut out := []
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot ∈ ours then
      for c in d.constants do
        if c matches .axiomInfo _ then out := c.name :: out
  return out

open Lean in
run_cmd do
  let env ← getEnv
  for m in [`WedgeShock.Main, `DetachedShock.Main, `MachBound.Main, `CriticalAngle.Cited, `Challenge] do
    unless env.header.moduleNames.contains m do throwError "module {m} is not checked"
  let l ← Elab.Command.liftCoreM ownAxioms
  unless l.isEmpty do throwError "the package declares axioms: {l}"


/-- info: 'critical_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_angle

/-- info: 'admissible_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admissible_above

/-- info: 'no_detached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_detached

/-- info: 'no_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_admissible

/-- info: 'steady_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms steady_angle

/-- info: 'limit_velocities_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_velocities_boundary

/-- info: 'limit_velocities_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_velocities_subset

/-- info: 'angles_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angles_separated

/-- info: 'critical_eq_detachment_supersonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_eq_detachment_supersonic

/-- info: 'critical_eq_detachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_eq_detachment

/-- info: 'strong_shock_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strong_shock_angles

/-- info: 'attached_at_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attached_at_critical

/-- info: 'example_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms example_angles

/-- info: 'CriticalAngle.corollary5_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.corollary5_of_inputs

/-- info: 'WedgeShock.main_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WedgeShock.main_of_cited

/-- info: 'CriticalAngle.θd_le_θc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.θd_le_θc

/-- info: 'CriticalAngle.reg_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.reg_reflect

/-- info: 'MachBound.uniformEllipticity_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MachBound.uniformEllipticity_of_inputs

/-- info: 'CriticalAngle.interiorEstimate_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.interiorEstimate_of_one

/-- info: 'CriticalAngle.quasiregular_of_reshetnyak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.quasiregular_of_reshetnyak

/-- info: 'CriticalAngle.Scaled.θc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.Scaled.θc

/-- info: 'CriticalAngle.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.exists_extension

/-- info: 'CriticalAngle.smooth_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CriticalAngle.smooth_near
