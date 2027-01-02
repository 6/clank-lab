import Planar.Stops

/-! Finite list of monitoring radii, with no upper cutoff on speed. -/
set_option autoImplicit false
open Filter
noncomputable section
namespace Planar

def radii (L : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2 * Real.log L⌋₊

theorem radii_card {L : ℝ} (h : 1 ≤ L) :
    ((radii L).card : ℝ) ≤ 2 * Real.log L := by
  unfold radii
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg h))

theorem radius_bin {L x : ℝ} (h : 2 ≤ x) (hL : x ≤ L) :
    ∃ n ∈ radii L, (2 : ℝ)^n ≤ x ∧ x < 2 * (2 : ℝ)^n := by
  obtain ⟨n,a,b⟩ := exists_nat_pow_near (show 1 ≤ x by linarith) (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ, mul_comm] at b
  refine ⟨n, Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, a, b⟩
  · cases n
    · simp at b
      linarith
    · omega
  · have le := Real.log_le_log (by positivity) (a.trans hL)
    rw [Real.log_pow] at le
    have half := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at half
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith)
      (Nat.cast_nonneg (α := ℝ) n)]

theorem radius_count (S : System) :
    ∀ᶠ W : ℝ in atTop,
    ((radii (side S (scale W))).card : ℝ) ≤ 2 * Real.log (side S (scale W)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with W hw
  have := S.pos
  exact radii_card (Real.one_le_rpow (Real.one_le_rpow hw (by positivity)) (by positivity))

end Planar
