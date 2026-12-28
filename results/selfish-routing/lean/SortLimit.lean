import Decay

/-! The sorting payments see a fixed ratio m/D. The number
of dyadic scales grows like S i while the strip shrinks like 1/i. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable (f : Family)

theorem sort_eq (i : ℕ) :
    (f.plan i).sort = f.s.sort +
      24*f.s.C*f.U*(1+f.s.R)*(f.plan i).risk +
      (5+24*(1-f.s.δ+f.U)*(1+f.s.R))*f.U*((f.plan i).risk*(f.plan i).buffer) := by
  let p := f.plan i
  change Data.allowance p.D p.m (1-f.s.δ) f.U f.s.C
    (p.risk*p.m) (p.risk*(f.U*p.buffer)) = _
  unfold Data.allowance Shape.sort
  have hD := f.E_pos
  rw [show (p.m:ℝ) = (1+f.s.R)*f.E^i from f.m_eq i,show (p.D:ℝ) = f.E^i from f.D_eq i]
  field_simp
  ring

theorem levels : Tendsto (fun i : ℕ => (((f.plan i).N:ℝ)+1)/i) atTop (𝓝 (f.S:ℝ)) := by
  refine (linear_ratio f.S (f.s.z+1)).congr' (Eventually.of_forall fun i => ?_)
  change _ = (((f.s.z+f.S*i:ℕ):ℝ)+1)/i
  push_cast
  ring

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem sort_limit : Tendsto (fun i => (f.plan i).sort) atTop (𝓝 f.s.sort) := by
  simp_rw [f.sort_eq]
  have H := ((h.risk.const_mul (24*f.s.C*f.U*(1+f.s.R))).const_add f.s.sort).add
    (h.risk_buffer.const_mul ((5+24*(1-f.s.δ+f.U)*(1+f.s.R))*f.U))
  simpa only [mul_zero,add_zero] using H

theorem factor_limit (c : ℝ) : Tendsto (fun i => (f.plan i).factor c) atTop
    (𝓝 (f.s.factor (1/f.P) c)) := by
  have hS := h.scale_pos
  have hd := h.shape.hd
  have hP := h.pos
  have ha := h.a_pos
  have H := (tendsto_const_nhds (x := 2*c)).div (f.levels.const_mul (f.a*f.s.δ^2)) (by positivity)
  have he : 2*c/(f.a*f.s.δ^2*f.S) = f.s.factor (1/f.P) c := by
    unfold Shape.factor a
    field_simp
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Pi.div_apply]
  change _ = 2*c / (f.a / i * f.s.δ^2) / (((f.plan i).N:ℝ)+1)
  field_simp

theorem start_limit : Tendsto (fun i => (f.plan i).start) atTop (𝓝 f.s.start) := by
  have H := ((h.risk_buffer.const_mul (f.U/f.s.r)).const_add (3*Data.base f.s.t)).const_mul
    (24/PinMass.c f.s.δ 1)
  rw [mul_zero,add_zero] at H
  exact H

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.sort_limit
#print axioms Traffic.V2.Dyadic.Family.Valid.factor_limit
#print axioms Traffic.V2.Dyadic.Family.Valid.start_limit
