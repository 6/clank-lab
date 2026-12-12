import Projection

namespace Challenge

/-- Replace two adjacent copies of a nonempty factor by one copy. -/
def step (w v : List (Fin 3)) : Prop :=
  ∃ a x b : List (Fin 3), x ≠ [] ∧ w = a ++ x ++ x ++ b ∧ v = a ++ x ++ b

/-- Count distinct terminal words reachable in zero or more steps. -/
noncomputable def reductCount (w : List (Fin 3)) : Nat :=
  {v | Relation.ReflTransGen step w v ∧ ¬ ∃ z, step v z}.ncard

theorem reductCount_eq (w : List (Fin 3)) : reductCount w = w.squareReductCount := by
  unfold reductCount List.squareReductCount
  congr 1
  ext v
  change (w.SquareReduces v ∧ ¬ ∃ z, List.SquareStep v z) ↔
    (w.SquareReduces v ∧ v.IsSquareFree)
  rw [← List.not_isSquareFree_iff_exists_squareStep, not_not]

theorem every_positive_count :
    ∀ k : Nat, 1 ≤ k → ∃ w : List (Fin 3), reductCount w = k := by
  simpa only [reductCount_eq, TernaryReducts.Claim] using TernaryReducts.all_positive

example : reductCount ([] : List (Fin 3)) = 1 :=
  (reductCount_eq []).trans (List.squareReductCount_eq_one_of_isSquareFree (by simp))

end Challenge

/-- info: 'Challenge.every_positive_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.every_positive_count

/-- info: 'TernaryReducts.all_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TernaryReducts.all_positive

/-- info: 'TernaryReducts.project_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TernaryReducts.project_step

/-- info: 'TernaryReducts.squareReducts_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TernaryReducts.squareReducts_eq_image

/-- info: 'TernaryReducts.has_eighty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TernaryReducts.has_eighty

/-- info: 'TernaryReducts.no_missing_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TernaryReducts.no_missing_positive
