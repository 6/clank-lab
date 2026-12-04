import Morphic

#print axioms MorphicWordCost.card_polynomialIntervals_le
#print axioms MorphicWordCost.divisors_subpower
#print axioms MorphicWordCost.hasGrowth_siblingIntervals
#print axioms MorphicWordCost.ZigzagTerm.hasGrowth_intervals
#print axioms MorphicWordCost.ZigzagTerm.hasGrowth_allIntervals
#print axioms MorphicWordCost.gap_tile
#print axioms MorphicWordCost.subpowerCover_of_polynomial_runs
#print axioms MorphicWordCost.MorphicCostZero
#print axioms MorphicWordCost.main_of_inputs

#print axioms MorphicWordCost.normalize_morphic
#print axioms MorphicWordCost.subpowerCover_of_zigzag
#print axioms MorphicWordCost.polynomialCover
#print axioms MorphicWordCost.longEdges_growth
#print axioms MorphicWordCost.polynomial_boundary_cover
#print axioms MorphicWordCost.polynomial_middle_cover
#print axioms MorphicWordCost.exponentialCover
#check @MorphicWordCost.cost_eq_zero_of_isMorphic

/--
info: 'MorphicWordCost.morphicSubpowerCover' depends on axioms: [propext,
 Classical.choice,
 MorphicWordCost.deviatov_lemma1_growth,
 MorphicWordCost.durand_theorem5,
 MorphicWordCost.smith_theorem3,
 Quot.sound]
-/
#guard_msgs in
#print axioms MorphicWordCost.morphicSubpowerCover

/--
info: 'MorphicWordCost.morphicWordCostZero' depends on axioms: [propext,
 Classical.choice,
 MorphicWordCost.deviatov_lemma1_growth,
 MorphicWordCost.durand_theorem5,
 MorphicWordCost.smith_theorem3,
 Quot.sound]
-/
#guard_msgs in
#print axioms MorphicWordCost.morphicWordCostZero

/--
info: 'MorphicWordCost.cost_eq_zero_of_isMorphic' depends on axioms: [propext,
 Classical.choice,
 MorphicWordCost.deviatov_lemma1_growth,
 MorphicWordCost.durand_theorem5,
 MorphicWordCost.smith_theorem3,
 Quot.sound]
-/
#guard_msgs in
#print axioms MorphicWordCost.cost_eq_zero_of_isMorphic
