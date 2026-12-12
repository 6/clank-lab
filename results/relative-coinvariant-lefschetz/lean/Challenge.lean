import Std

namespace RelativeCoinvariant

/-- Coefficient of c^q in the power sum p_n after a = 0, b = d = 1.
Weight determines the missing power of b before evaluation at b = 1. -/
def power : Nat → Nat → Int
  | 0, q => if q = 0 then 4 else 0
  | 1, _ => 0
  | 2, q => if q = 0 then -2 else 0
  | 3, q => if q = 1 then 3 else 0
  | n + 4, q => -power (n + 2) q - power n q +
      (match q with | 0 => 0 | j + 1 => power (n + 1) j)

/-- Coordinate of a monomial multiple of p_n with c-exponent shift s. -/
def coordinate (n s q : Nat) : Int :=
  if s ≤ q then power n (q - s) else 0

/-- Evaluate the integral functional on the ordered weight-25 coefficients. -/
def functional (v : Nat → Int) : Int :=
  21 * v 1 - 7 * v 3 + 11 * v 5 - 21 * v 7

/-- Exponents of c for monomials of weight d in b,c (weights 2,3). -/
def exponents (d : Nat) : List Nat :=
  (List.range (d / 3 + 1)).filter fun q => (d - 3*q) % 2 == 0

/-- Coefficient of t^d in the product of the geometric sums for the weights. -/
def hilbert : List Nat → Nat → Nat
  | [], d => if d = 0 then 1 else 0
  | w :: ws, d => ((List.range 7).map fun k =>
      if k*w ≤ d then hilbert ws (d - k*w) else 0).sum

theorem rank_obstruction :
    exponents 25 = [1,3,5,7] ∧ exponents 11 = [1,3] ∧ exponents 4 = [0] ∧
    (exponents 7).map (power 7) = [0] ∧
    functional (coordinate 14 1) = 0 ∧ functional (coordinate 14 3) = 0 ∧
    functional (coordinate 21 0) = 0 ∧
    functional (fun q => if q = 1 then 1 else 0) = 21 := by decide

set_option maxRecDepth 16000 in
theorem hilbert_window :
    (List.range 13).map (fun i => hilbert [1,2,3,4] (24+i)) =
      [74,74,78,78,82,80,83,80,82,78,78,74,74] := by decide

/-- info: 'RelativeCoinvariant.rank_obstruction' does not depend on any axioms -/
#guard_msgs in
#print axioms rank_obstruction
/-- info: 'RelativeCoinvariant.hilbert_window' does not depend on any axioms -/
#guard_msgs in
#print axioms hilbert_window

end RelativeCoinvariant
