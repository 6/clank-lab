import Probe.Packing

open MeasureTheory
noncomputable section
namespace Probe


variable {a b c d I J t : ℝ} {cap w r : Density}

private theorem ray (hw : Arm w a b I J) (hr : Arm r c d I J)
    (hi : 0 < I) (ha : 0 < a) (ht : a*t+b=0) (hc : 0 ≤ c) (hd : 0 ≤ c*t+d)
    (hn : ∀ e, 0 ≤ cap e)
    (hb : ∀ e, 0 ≤ a*e+b → 0 ≤ c*e+d → w e + r e ≤ cap e) : Fits cap I J := by
  refine half_line (hw.rises ha ht) hi hn ?_
  intro e he
  have h : 0 ≤ c*e+d := by linarith only [hd, mul_le_mul_of_nonneg_left he hc]
  exact (le_add_of_nonneg_right (hr.pos e h)).trans <|
    hb e (by linarith only [ht, mul_le_mul_of_nonneg_left he ha.le]) h

private theorem at_root (ha : a ≠ 0) (b : ℝ) : a * (-b/a) + b = 0 := by
  field_simp
  ring

private theorem choose (hw : Arm w a b I J) (hr : Arm r c d I J)
    (hi : 0 < I) (ha : 0 < a) (hn : ∀ e, 0 ≤ cap e)
    (hb : ∀ e, 0 ≤ a*e+b → 0 ≤ c*e+d → w e + r e ≤ cap e) : Fits cap I J := by
  have ht := at_root ha.ne' b
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hp := at_root hc.ne d
    refine finite_band (hw.rises ha ht) (hr.falls hc hp) hi hn ?_
    intro e h h'
    exact hb e (by linarith only [ht, mul_le_mul_of_nonneg_left h ha.le])
      (by linarith only [hp, mul_le_mul_of_nonpos_left h' hc.le])
  · subst c
    have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (by simpa using hr.balance) hi
    exact ray hw hr hi ha ht le_rfl (by simpa) hn hb
  · have hp := at_root hc.ne' d
    rcases le_total (-d/c) (-b/a) with h | h
    · exact ray hw hr hi ha ht hc.le
        (by linarith only [hp, mul_le_mul_of_nonneg_left h hc.le]) hn hb
    · refine ray hr hw hi hc hp ha.le
        (by linarith only [ht, mul_le_mul_of_nonneg_left h ha.le]) hn ?_
      intro e he he'
      rw [add_comm]
      exact hb e he' he

/-- A positive net series current can be placed in the available headroom
using only the energies where both affinities are nonnegative. -/
theorem pack (hw : Arm w a b I J) (hr : Arm r c d I J)
    (hi : 0 < I) (hs : 0 < a+c) (hn : ∀ e, 0 ≤ cap e)
    (hb : ∀ e, 0 ≤ a*e+b → 0 ≤ c*e+d → w e + r e ≤ cap e) : Fits cap I J := by
  rcases lt_or_ge 0 a with ha | ha
  · exact choose hw hr hi ha hn hb
  · refine choose hr hw hi (by linarith) hn ?_
    intro e he he'
    rw [add_comm]
    exact hb e he' he

end Probe
