import Mathlib

/-! The cubic system, the quintic curve and the cofactor as real functions. -/

namespace AlgebraicLimitCycles

/-- The curve `y³ + x(x²-1)y² + (x²-1)²(17(3x+1)/20000 + y/10)`. -/
noncomputable def fR (x y : ℝ) : ℝ :=
  y ^ 3 + x * (x ^ 2 - 1) * y ^ 2 + (x ^ 2 - 1) ^ 2 * (17 / 20000 * (3 * x + 1) + y / 10)

/-- First component of the field. -/
noncomputable def pR (x y : ℝ) : ℝ :=
  -(x * y ^ 2) - (x ^ 2 - 1) * (3 * (17 / 20000 * (3 * x + 1)) + y / 5)

/-- Second component of the field. -/
noncomputable def qR (x y : ℝ) : ℝ :=
  -(3 * y ^ 3) + 2 * x * y ^ 2 + (x ^ 2 - 1) * (2 * (17 / 20000 * (3 * x + 1)) + y / 5)
    - 4 * x * y * (17 / 20000 * (3 * x + 1) + y / 10) - 51 / 20000 * (x ^ 2 - 1) * y

/-- The cofactor. -/
noncomputable def kR (x y : ℝ) : ℝ :=
  647 / 4000 * x ^ 2 + 14 / 5 * x * y - 51 / 5000 * x - 9 * y ^ 2 - 3847 / 20000

end AlgebraicLimitCycles
