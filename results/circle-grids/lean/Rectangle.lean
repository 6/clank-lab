import Rectangle.Disks
import Rectangle.Ten
import Rectangle.Thin
import Rectangle.Hole
import Rectangle.Square

namespace Rectangle

/-- Nine congruent disks in any rectangle have density at most π/4. -/
theorem nine : Claim 9 :=
  main_of_inputs ⟨thin, transition, fiveRows, middle, square⟩

theorem optimalNine : Bound 9 ∧ Attains 9 :=
  ⟨bound_of_claim (by decide) nine,attainsNine⟩

theorem optimalTen : Bound 10 ∧ Attains 10 :=
  ⟨bound_of_claim (by decide) ten,attainsTen⟩

#print axioms main_of_inputs
#print axioms nine
#print axioms optimalNine
#print axioms optimalTen
#print axioms eleven

end Rectangle
