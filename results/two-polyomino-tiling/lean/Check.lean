import Main

/-! Checks of the statements, small examples of the definitions, and the axioms used. -/

namespace TwoPolyominoes

/-- The statement with one tile fixed, with no abbreviation of our own but the definitions of the objects. -/
example : ¬ ∃ d : List (ℕ × ℕ) → Bool, Computable d ∧
    ∀ P, IsPolyomino P → (d P = true ↔ TileThePlane (cells P) (cells letterI)) := oneGiven

/-- The statement with both tiles given. -/
example : ¬ ∃ d : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable d ∧
    ∀ P Q, IsPolyomino P → IsPolyomino Q → (d (P, Q) = true ↔ TileThePlane (cells P) (cells Q)) := bothGiven

/-- The letter I is a connected polyomino with 14 cells. -/
example : IsPolyomino letterI ∧ letterI.length = 14 ∧ letterI.Nodup := ⟨TwoPoly.filler_connected, rfl, by decide⟩

/-- Two cells that meet only in a corner are not a connected polyomino. -/
example : ¬ IsPolyomino [(0, 0), (1, 1)] := by
  rintro ⟨-, h⟩
  rcases Relation.ReflTransGen.cases_head (h (0, 0) (by simp) (1, 1) (by simp)) with e | ⟨c, ⟨hc, ha⟩, -⟩
  · simp at e
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Adjacent] at ha

/-- Unit squares tile the plane, so `TileThePlane` can hold. -/
example : TileThePlane (cells [(0, 0)]) (cells letterI) := (tile_iff _ _).2 TwoPoly.square_tiles

/-- Copies of the letter I alone do not, so it can fail, and every tiling by `P` and the letter I uses `P`. -/
example : ¬ TileThePlane (cells letterI) (cells letterI) := fun h => TwoPoly.filler_alone ((tile_iff _ _).1 h)

end TwoPolyominoes

/-! The reduction from Wang tiles and the two theorems with the undecidability of Wang tiling as a hypothesis use Lean's
three standard axioms. -/

/-- info: 'TwoPoly.poly_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TwoPoly.poly_iff
/-- info: 'TwoPolyominoes.oneGiven_of_wang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TwoPolyominoes.oneGiven_of_wang
/-- info: 'TwoPolyominoes.bothGiven_of_wang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TwoPolyominoes.bothGiven_of_wang

/-! The theorems without that hypothesis also use the axioms by which `lean-wang` evaluates finite checks with compiled code. -/

/--
info: 'TwoPolyominoes.oneGiven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.alphabet_length._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.horizontalMatchesHaveExpectedThin._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.verticalMatchesHaveExpectedThin._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.allHorizontalBoundariesReflected._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.allVerticalBoundariesReflected._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalFreeLine.evenBaseComplete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalFreeLine.evenLocalComplete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddFreeLineData.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddShadeBase.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.balance_of_allowed._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_none_weights_zero._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_north_has_positive_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_south_has_negative_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.not_right_negative_and_up_negative_of_allowed._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_east_has_positive_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_none_weights_zero._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_west_has_negative_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.weights_eq_of_segment._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_east_of_horizontal_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_southEast_of_turn_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_south_of_vertical_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedRedCycles.expansionRules._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.PlaneRedBoards.depthTwo_supertile_eq_iterateRefine._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.QuarterGeometry.fixedBoard_oriented._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedCycles.every_depthTwo_supertile_has_fixed_redCycle._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphLocalCoverage.allParentsCovered_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphLocalCoverage.baseCovered_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_3,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_4,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_5,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_6,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.closedValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.cornerTransitionsValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.initialState_mem._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.statesValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_2,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_3,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_4,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachableClosed_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachablePairsValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachableStructureValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.seed_mem_reachable._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.SparseFreeLinePlaneMarkedGrid.marker_refines._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddShadeMarkedFreeGrid.baseMarker_constant._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalShadeGeometry.sparseBlocksComplete_eq_true._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalShadeMarkedFreeGrid.baseMarker_constant._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.FiniteRecognizability.auditCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.FiniteRecognizability.followerTablesCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Primitivity.allChildrenTableCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Primitivity.allReachAllAtFive._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Quarters.allQuarterTilesDistinct._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedCycles.allRedCycleExpansionRules._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_2✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_3✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_4✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.modelData_seed_parent._native.native_decide.ax_1_1✝]
-/
#guard_msgs (whitespace := lax) in #print axioms TwoPolyominoes.oneGiven
/--
info: 'TwoPolyominoes.bothGiven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.alphabet_length._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.horizontalMatchesHaveExpectedThin._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.verticalMatchesHaveExpectedThin._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.allHorizontalBoundariesReflected._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.allVerticalBoundariesReflected._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalFreeLine.evenBaseComplete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalFreeLine.evenLocalComplete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddFreeLineData.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddShadeBase.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.balance_of_allowed._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_none_weights_zero._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_north_has_positive_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.horizontal_south_has_negative_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.not_right_negative_and_up_negative_of_allowed._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_east_has_positive_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_none_weights_zero._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.vertical_west_has_negative_weight._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightHeightWeights.weights_eq_of_segment._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_east_of_horizontal_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_southEast_of_turn_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedLightSegments.segment_eq_south_of_vertical_edges._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.OrientedRedCycles.expansionRules._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.PlaneRedBoards.depthTwo_supertile_eq_iterateRefine._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.QuarterGeometry.fixedBoard_oriented._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedCycles.every_depthTwo_supertile_has_fixed_redCycle._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphLocalCoverage.allParentsCovered_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphLocalCoverage.baseCovered_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.complete_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_3,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_4,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_5,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphRefinement.componentAt_fineGrid_southwest._native.native_decide.ax_1_6,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.closedValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.cornerTransitionsValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.initialState_mem._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedCarrierBorderHierarchy.statesValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_2,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_3,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSignals.isMarkerQuarterTile_quarterTile_eq_true_iff._native.native_decide.ax_1_4,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachableClosed_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachablePairsValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.reachableStructureValid_eq_true._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.seed_mem_reachable._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.SparseFreeLinePlaneMarkedGrid.marker_refines._native.native_decide.ax_1_1,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalOddShadeMarkedFreeGrid.baseMarker_constant._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalShadeGeometry.sparseBlocksComplete_eq_true._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.CanonicalShadeMarkedFreeGrid.baseMarker_constant._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.FiniteRecognizability.auditCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.FiniteRecognizability.followerTablesCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Primitivity.allChildrenTableCorrect._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Primitivity.allReachAllAtFive._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.Quarters.allQuarterTilesDistinct._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedCycles.allRedCycleExpansionRules._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_1✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_2✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_3✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.RedShadeGraphCoarsening.local_refinedPort_present._native.native_decide.ax_1_4✝,
 LeanWang.OllingerRobinson.Figure13Layers.Closed104.ShadedSubstitution.modelData_seed_parent._native.native_decide.ax_1_1✝]
-/
#guard_msgs (whitespace := lax) in #print axioms TwoPolyominoes.bothGiven
