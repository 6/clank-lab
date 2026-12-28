import Family

/-! The two expected buffer losses go to zero. This is
independent of how large the fixed cap is. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable (f : Family)

theorem buffer_poly : Subexp (fun i => (f.plan i).buffer) := by
  change Subexp (fun i : ℕ => ExRoads.bufferBound (i^2) (i^3) (Data.base f.s.t) f.s.t)
  unfold ExRoads.bufferBound
  push_cast
  open Subexp in
    exact add (const _) (divide (scale (add (mul (add (add (pow index 3)
      (scale (pow index 2) 3)) (const _)) (const _)) (const _)) 2) _)

theorem budget_poly : Subexp (fun i => (f.plan i).funds 1) := by
  open Subexp in
    exact scale (add (const ((1-f.s.δ)*Data.base f.s.t)) (scale f.buffer_poly (f.U*1))) 2

theorem trials_poly : Subexp (fun i => (((f.plan i).K:ℝ)+1)) := by
  change Subexp (fun i : ℕ => ((i^2:ℕ):ℝ)+1)
  push_cast
  exact Subexp.add (Subexp.pow Subexp.index 2) (Subexp.const 1)

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem risk : Tendsto (fun i => (f.plan i).risk) atTop (𝓝 0) := by
  have hB := h.B_pos
  have hd := h.shape.hd
  have H := Subexp.exp_decay f.trials_poly
    (show -f.B*f.s.δ*3/4 < 0 by rw [neg_mul,neg_mul,neg_div]; exact neg_lt_zero.mpr (by positivity))
  refine H.congr' (Eventually.of_forall fun i => ?_)
  change _ = (((f.plan i).K:ℝ)+1) * exp (-(f.B*i) * f.s.δ * 3 / 4)
  ring_nf

theorem risk_buffer : Tendsto (fun i => (f.plan i).risk * (f.plan i).buffer) atTop (𝓝 0) := by
  have hB := h.B_pos
  have hd := h.shape.hd
  have H := Subexp.exp_decay (Subexp.mul f.trials_poly f.buffer_poly)
    (show -f.B*f.s.δ*3/4 < 0 by rw [neg_mul,neg_mul,neg_div]; exact neg_lt_zero.mpr (by positivity))
  refine H.congr' (Eventually.of_forall fun i => ?_)
  change _ = (((f.plan i).K:ℝ)+1) * exp (-(f.B*i) * f.s.δ * 3 / 4) * (f.plan i).buffer
  ring_nf

theorem mark_buffer : Tendsto (fun i => (f.plan i).mark * (f.plan i).buffer) atTop (𝓝 0) := by
  have hB := h.B_pos
  have hd := h.shape.hd
  have H := Subexp.exp_decay (Subexp.mul f.trials_poly f.buffer_poly)
    (show -f.B*f.s.δ/2 < 0 by rw [neg_mul,neg_div]; exact neg_lt_zero.mpr (by positivity))
  refine H.congr' (Eventually.of_forall fun i => ?_)
  change _ = (((f.plan i).K:ℝ)+1) * exp (-(f.B*i) * f.s.δ / 2) * (f.plan i).buffer
  ring_nf

theorem funds : Tendsto (fun i => (f.plan i).funds (f.plan i).mark) atTop (𝓝 (2*f.s.C)) := by
  have H := ((h.mark_buffer.const_mul (f.U:ℝ)).const_add f.s.C).const_mul 2
  rw [mul_zero,add_zero] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  change 2 * (f.s.C + ↑f.U * ((f.plan i).mark * (f.plan i).buffer)) = 2 * (f.s.C + ↑f.U * (f.plan i).mark * (f.plan i).buffer)
  rw [mul_assoc]

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.risk_buffer
#print axioms Traffic.V2.Dyadic.Family.Valid.funds
