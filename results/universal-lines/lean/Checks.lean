import Endpoint

/-! Axiom guards: the build fails if the endpoint or a main lemma uses `sorry` or a new
axiom. -/

/-- info: 'bkp_universal_lines_d4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bkp_universal_lines_d4

/-- info: 'BKP.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BKP.core

/-- info: 'BKP.normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BKP.normalForm

/-- info: 'BKP.smooth_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BKP.smooth_dense
