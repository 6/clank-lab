import DividedPeriod

open CubicPeriod

/-- The divided cubic character sum, written in the basis 1, ζ. -/
example (g u v w : Int) (b : Bool) (hg : g % 3 ≠ 0)
    (ht : -3 * (u + v + w) = (if b then -2 else 1) * (-3 * g)) :
    ((u - w) + (v - w)) % 3 ≠ 0 ∧ (u - w, v - w) ≠ (0, 0) :=
  divided_transfer g u v w b hg ht

example (a b m n : Int) (h : a = b) :
    ((a - m) - 2*m) - ((b - n) - 2*n) = -3*(m-n) := raw_period a b m n h

example : (2 - 1 : Int) % 3 = 1 ∧ -3 * (2 - 1 : Int) = -3 := calibration

/-- info: 'CubicPeriod.divided_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CubicPeriod.divided_transfer

/-- info: 'CubicPeriod.raw_period' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CubicPeriod.raw_period

/-- info: 'CubicPeriod.calibration' does not depend on any axioms -/
#guard_msgs in
#print axioms CubicPeriod.calibration
