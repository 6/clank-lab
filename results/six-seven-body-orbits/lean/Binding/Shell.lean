import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-! Exponents for the weighted shell in Appendix B. The variable z
is the logarithm of D to base v. The estimate of the weighted phase
volume itself is separate. -/
namespace SixSeven.Binding

def shellPower (d m z : ℝ) : ℝ :=
  -d - 2 + (1 - 1.95)*d + m*(m-1) + min ((1+z)*d) ((1+z)*m)

def workPower (z : ℝ) : ℝ := -5 - 4*z
def transitionPower (z : ℝ) : ℝ := 1 + 1.95 - 3*(2+z)

theorem six_shell {d z : ℝ} (hd : 4 ≤ d) :
    shellPower d 3 z + workPower z ≤ -4.8 ∧
    shellPower d 3 z + transitionPower z ≤ -3.85 := by
  unfold shellPower workPower transitionPower
  have h := min_le_right ((1+z)*d) ((1+z)*3)
  have h' := min_le_left ((1+z)*d) ((1+z)*3)
  constructor
  · rcases le_total z (-1) with hz | hz
    · linarith [mul_nonpos_of_nonpos_of_nonneg (show 1+z ≤ 0 by linarith) (sub_nonneg.mpr hd)]
    · linarith
  · linarith

theorem seven_shell {z : ℝ} (hh : z ≤ 1) :
    shellPower 7 4 z + workPower z ≤ -4.65 ∧
    shellPower 7 4 z + transitionPower z ≤ -1.7 := by
  unfold shellPower workPower transitionPower
  have h := min_le_right ((1+z)*7) ((1+z)*4)
  constructor <;> linarith

end SixSeven.Binding
