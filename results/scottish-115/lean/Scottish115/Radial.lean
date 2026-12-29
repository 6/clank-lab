import Scottish115.Cone

noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf

open scoped Classical

/-- Radial projection. Its arbitrary value at zero is never used on a tube. -/
def rad (v : V) : M := if h : v = 0 then point 1 0 (by simp) else
  ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem rad_val {v : V} (h : v ≠ 0) : (rad v).val = ‖v‖⁻¹ • v := by simp [rad,h]

theorem rad_cont {v : V} (h : v ≠ 0) : ContinuousAt rad v := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc : ContinuousAt (fun x : V => ‖x‖⁻¹ • x) v :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  apply hc.congr
  filter_upwards [continuousAt_id.eventually_ne h] with x hx
  exact (rad_val hx).symm

theorem restore (v : V) : ‖v‖ • (rad v).val = v := by
  by_cases h : v = 0
  · simp [h]
  rw [rad_val h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem rad_of_ray {x : M} {r : ℝ} (hr : 0 < r) : rad (r • x.val) = x := by
  have h : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply Subtype.ext
  rw [rad_val (smul_ne_zero hr.ne' h), norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    show ‖x.val‖ = 1 by simp, mul_one, inv_smul_smul₀ hr.ne']

@[simp] theorem rad_self (x : M) : rad x.val = x := by
  simpa using rad_of_ray (x := x) zero_lt_one

theorem rad_phase (θ : ℝ) {v : V} (h : v ≠ 0) :
    rad (phase θ • v) = rot θ (rad v) := by
  apply Subtype.ext
  rw [rad_val (smul_ne_zero (phase_ne _) h), norm_smul, phase_norm, one_mul,
    rot_val, rad_val h, smul_comm]

theorem dist_rad (v : V) (x : M) : dist (rad v) x ≤ 2 * dist v x.val := by
  have h : dist v (rad v).val = |‖v‖ - 1| := by
    rw [dist_eq_norm]
    calc
      _ = ‖(‖v‖ - 1) • (rad v).val‖ := by rw [sub_smul, restore, one_smul]
      _ = _ := by simp [norm_smul]
  have hs := abs_norm_sub_norm_le v x.val
  rw [show ‖x.val‖ = 1 by simp, ← dist_eq_norm] at hs
  rw [Subtype.dist_eq]
  have ht := dist_triangle (rad v).val v x.val
  rw [dist_comm _ v, h] at ht
  linarith

theorem rad_ray {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (he : rad v = rad w) :
    ∃ r : ℝ, 0 < r ∧ v = (r:ℂ) • w := by
  refine ⟨‖v‖ * ‖w‖⁻¹, mul_pos (norm_pos_iff.mpr hv) (inv_pos.mpr (norm_pos_iff.mpr hw)), ?_⟩
  rw [Complex.coe_smul, mul_smul, ← rad_val hw, ← he, restore]

end Scottish115.Ribbon
