import Endpoint
import PositiveA
import PositiveBTail

namespace Marin

theorem positive : Positive := by
  intro p h
  apply lift_pos
  induction h with
  | start => exact .normal normal_seed
  | turn _ ih => exact lift_rot ih
  | A _ ih => exact lift_A ih
  | B _ ih => exact lift_B ih

end Marin

#print axioms Marin.positive
