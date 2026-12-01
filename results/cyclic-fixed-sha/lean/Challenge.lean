import Assembly

/-! Public statement of the conditional deduction. Arithmetic hypotheses
and their interpretation are given in the paper. Elements of `A` are the
positive exponents of the cyclic factors, counted with multiplicity. -/

namespace CyclicFixedSha

example {F P K : Type} [Lean.Grind.Field K] {o : Objects F P} {p : Nat}
    {S : Nat → K} {a c : K} (i : Inputs o p S a c) :
    ∀ A, (∀ x ∈ A, 0 < x) →
      (∃ support B, ∀ n, B ≤ n → ∃ L,
        o.logDegree L = n ∧ o.cyclicReal L ∧ o.goodSupport L ∧
        o.totalAtP L ∧ o.tameSupport L = support ∧ o.wildNormOnto L ∧
        o.rankZero L ∧ o.finiteMW L ∧ o.finitePrimarySha L ∧
        (o.fixedType L).Perm A ∧ o.tameCount L = (A.length + 1) / 2) ∧
      ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
        (o.fixedType L).Perm A → (A.length + 1) / 2 ≤ o.tameCount L :=
  main_of_inputs i

open BsdCyclicFixedSha

example : pairFactors [3, 2, 1] = [(3, 2), (1, 0)] := by decide
example : pairFactors [] = [] := by decide
example : cyclicPowerOrder (3 ^ 5) 3 = 3 ^ 4 := by decide

/-- info: 'BsdCyclicFixedSha.hecke_succ_total' does not depend on any axioms -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.hecke_succ_total

/-- info: 'BsdCyclicFixedSha.cyclicPowerOrder_dvd_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.cyclicPowerOrder_dvd_iff

/-- info: 'BsdCyclicFixedSha.diagonalPowerOrder_dvd_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonalPowerOrder_dvd_iff

/-- info: 'BsdCyclicFixedSha.tame_trivial_iff_order_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.tame_trivial_iff_order_dvd

/-- info: 'BsdCyclicFixedSha.diagonal_power_dichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonal_power_dichotomy

/-- info: 'BsdCyclicFixedSha.diagonal_avoids_finite_exceptions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonal_avoids_finite_exceptions

/-- info: 'BsdCyclicFixedSha.ramification_lower_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.ramification_lower_bound

/-- info: 'BsdCyclicFixedSha.optimal_ramification_packing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.optimal_ramification_packing

/-- info: 'BsdCyclicFixedSha.hecke_primitive_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.hecke_primitive_nonzero

/-- info: 'CyclicFixedSha.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CyclicFixedSha.main_of_inputs

end CyclicFixedSha
