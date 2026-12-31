import DensityShiftD.Params
import DensityShiftD.Reduction
import DensityShiftD.General

/-!
# Density shifts on `ℤ^d` of exponent strictly between `d - 1` and `d` are not sofic
-/

namespace DensityShiftD

/-- **Main theorem.** For every `d ≥ 2` and every real `a` with `d - 1 < a < d`, the shift on
`ℤ^d` of the configurations with at most `n ^ a` true cells in every cube of side `n ≥ 1` is
not the letter-to-letter image of a nearest-neighbour shift of finite type. -/
theorem densityShift_not_sofic :
    ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, (d : ℝ) - 1 < a → a < d → ¬ IsSofic (densityShift d a) :=
  main_of_inputs inputs_densityShift

/-- The same with the general definition of sofic: arbitrary finite sets of forbidden finite
patterns, arbitrary block codes. -/
theorem densityShift_not_soficGeneral :
    ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, (d : ℝ) - 1 < a → a < d → ¬ IsSoficGeneral (densityShift d a) :=
  fun d hd a h1 h2 h => densityShift_not_sofic d hd a h1 h2 h.isSofic

end DensityShiftD
