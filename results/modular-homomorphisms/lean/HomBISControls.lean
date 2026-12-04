import HomHardness

/-! Small exact instances of the source problem for prime hardness. -/
namespace HomHardness

def singlePair (adjacent : Bool) : BipartiteInput := ⟨1, 1, fun _ _ => adjacent⟩

def emptyInput : BipartiteInput := ⟨0, 0, fun i => Fin.elim0 i⟩

theorem boundary_controls :
    weightedBIS 2 0 1 (singlePair true) = 0 ∧
    weightedBIS 2 1 0 (singlePair true) = 0 ∧
    weightedBIS 2 1 1 (singlePair true) = 1 ∧
    weightedBIS 3 1 1 (singlePair true) = 0 ∧
    weightedBIS 3 1 2 (singlePair true) = 1 ∧
    weightedBIS 3 1 2 (singlePair false) = 0 ∧
    weightedBIS 2 1 1 emptyInput = 1 := by decide

end HomHardness

#print axioms HomHardness.boundary_controls
