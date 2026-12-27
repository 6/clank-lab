import Star.Graph
import Star.Local
import Star.SmallCases
import Star.Scan

/-! The IC-index of the once-subdivided star with `n ≥ 4` arms is `3 ^ n + 3`. -/

namespace Spider

/-- The six steps of the proof: the lower bound, the cases `n = 4, 5`, the first interval,
the interval advance for at least three arms and for two arms, and the last arm. -/
theorem steps : Inputs :=
  ⟨construction, small_cases small_scan_4 small_scan_5, initial_interval,
    advance_interval, advance_two, last_arm⟩

end Spider

namespace SubdividedStar

/-- E. Salehi, S.-M. Lee and M. Khatirinejad, *IC-Colorings and IC-Indices of Graphs*,
Discrete Mathematics 299 (2005), 297–310, Conjecture 2.5. -/
theorem icIndex_eq : Statement := fun n hn =>
  hasICIndex_of_list (Spider.icIndex_of_claim (Spider.main_of_inputs Spider.steps) n hn)

end SubdividedStar
