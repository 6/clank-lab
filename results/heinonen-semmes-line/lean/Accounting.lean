import Reduction
import Mathlib.MeasureTheory.Measure.Real

open Finset
namespace LineCase

theorem geo_bound (n : ℕ) : (∑ k ∈ range n, (1 : ℝ) / 2^k) ≤ 2 := by
  suffices (∑ k ∈ range n, (1 : ℝ) / 2^k) + 2/2^n = 2 by
    linarith [show (0:ℝ) ≤ 2/2^n by positivity]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have : (2:ℝ)/(2^n * 2) = 1/2^n := by ring
    rw [this]
    convert ih using 1
    ring

end LineCase
