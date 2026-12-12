import Defant1243.Checks
import Defant1243.Extracts
import Defant1243.PhysicalRecurrences

namespace Defant1243

/-- The stated binomial count for West-singleton permutations avoiding 231 and 1243. -/
theorem card_unique_avoiders : Claim :=
  main_of_inputs ⟨physical_recurrences, extracts⟩

/-- info: 'Defant1243.card_unique_avoiders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_unique_avoiders

end Defant1243
