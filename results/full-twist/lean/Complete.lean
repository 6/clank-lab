/- All 15 inputs to the original reduction. The theorem is unconditional. -/
import Copy
namespace Spokes

theorem inputs : Inputs where
  trivialBraid := trivialBraid
  emptySpokes := emptySpokes
  erase := erase
  split := split
  bridge := bridge
  high := high
  low := low
  plain := plain
  liftHigh := liftHigh
  liftLow := liftLow
  lastFirst := lastFirst
  copyFirst := copyFirst
  complement := complement
  coset := coset
  comb := comb

theorem cyclic_full_twist : Claim := main_of_inputs inputs

theorem cyclic_full_twist_explicit (n : ℕ) (hn : 1 ≤ n) (w : Events) (h : Cyclic n w) :
    Cong (Artin n) (product w) (half n ++ half n) := cyclic_full_twist n hn w h

#print axioms cyclic_full_twist
#print axioms cyclic_full_twist_explicit

end Spokes
