import Common.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace SixSeven
open Filter
open scoped Topology

lemma a_upper (n : ℕ) : a n ≤ 0.79 := by unfold a; split <;> norm_num

lemma s_pos (n : ℕ) {v : ℝ} (hv : 0 < v) : 0 < s n v :=
  Real.rpow_pos_of_pos hv _

lemma endpoint_decay (n : ℕ) (T : ℝ) :
    Tendsto (fun v : ℝ => (1 + T*v / s n v) * (1 / (v^2 * s n v)^3)) atTop (𝓝 0) := by
  have h := a_upper n
  have h₁ := tendsto_rpow_neg_atTop (show 0 < (2 + -a n)*↑(3:ℕ) by norm_num; linarith)
  have h₂ := tendsto_rpow_neg_atTop (show 0 < (2 + -a n)*↑(3:ℕ) - (1 - -a n) by
    norm_num; linarith)
  have h₃ := h₁.add (h₂.const_mul T)
  rw [mul_zero, add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  dsimp only [s]
  rw [neg_sub, Real.rpow_sub hv, Real.rpow_sub hv, Real.rpow_one, Real.rpow_neg hv.le,
    Real.rpow_mul_natCast hv.le, Real.rpow_add hv, Real.rpow_two]
  ring

lemma slow_decay (n : ℕ) :
    Tendsto (fun v : ℝ => v ^ (1.20 : ℝ) / (s n v * v^2)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (show 0 < (-a n + 2) - 1.20 by linarith [a_upper n])
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  dsimp only [s]
  rw [neg_sub, Real.rpow_sub hv, Real.rpow_add hv, Real.rpow_two]

end SixSeven
