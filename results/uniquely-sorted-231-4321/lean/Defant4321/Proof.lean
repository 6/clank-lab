import Defant4321.PhysicalRecurrence
import Defant4321.Count

namespace Defant4321

open scoped BigOperators

private theorem counts_maxSplit : Count.MaxSplit C := by
  intro d n h
  simpa only [Nat.pos_iff_ne_zero, ite_not] using C_succ d n h

theorem card_unique_avoiders : Claim :=
  main_of_inputs (inputs_of_extract (Count.count_odd C C_zero_length C_zero_height
    counts_maxSplit C_zero_bound))

end Defant4321
