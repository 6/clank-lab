/-
  Axioms.lean — Kernel axiom audit via `#guard_msgs` for the graph-level lemmas
  in `GraphDef` and the arithmetic/combinatorial/incidence side lemmas in
  `ErskineCore`. Every theorem depends exclusively on Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no
  `Lean.ofReduceBool`, and no custom axioms.
-/

import Main

/-- info: 'ErskineGraph.dkq_unique_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineGraph.dkq_unique_line

/-- info: 'ErskineGraph.dkq_unique_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineGraph.dkq_unique_point

/-- info: 'ErskineGraph.dkq_c4_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErskineGraph.dkq_c4_free

/-- info: 'ErskineGraph.cd_c4_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErskineGraph.cd_c4_free

/-- info: 'ErskineCore.burnside_fixed_point_divisibility' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.burnside_fixed_point_divisibility

/-- info: 'ErskineCore.no_polarity_congruence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.no_polarity_congruence

/-- info: 'ErskineCore.hamming_dimension_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.hamming_dimension_contradiction

/-- info: 'ErskineCore.not_dvd_choose_pred_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.not_dvd_choose_pred_pow

/-- info: 'ErskineCore.lte_prime_power_quotient_impossible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.lte_prime_power_quotient_impossible

/-- info: 'ErskineCore.div_prime_power_quotient_impossible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.div_prime_power_quotient_impossible

/-- info: 'ErskineCore.monomial_no_double_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.monomial_no_double_collision

/-- info: 'ErskineCore.two_distinct_pows_ne_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.two_distinct_pows_ne_double

/-- info: 'ErskineCore.base3_four_pow_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.base3_four_pow_red

/-- info: 'ErskineCore.OddFieldGe5.w2q_distance6_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErskineCore.OddFieldGe5.w2q_distance6_characterization
