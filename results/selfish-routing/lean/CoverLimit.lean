import ScreenLimit

/-! The leak and the strip width vanish. Only the fixed
fraction for rounding, the prefix and the two outside losses remain. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology

namespace Valid
variable {f : Family} {ε : ℝ} (h : f.Valid ε)
include h

theorem leak_limit : Tendsto (fun i => (f.plan i).leak) atTop (𝓝 0) := by
  let γ := 1/f.s.δ^2
  have h₁ := recip_index.const_mul γ
  have H := h₁.div (h₁.add_const f.B) (by rw [mul_zero,zero_add]; exact h.B_pos.ne')
  rw [mul_zero,zero_div] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  change γ*(1/i) / (γ*(1/i)+f.B) = γ/(γ+f.B*i)
  field_simp

theorem coverage_limit : Tendsto (fun i => (f.plan i).coverage) atTop (𝓝 f.s.coverage) := by
  have h₁ := ((recip_index.const_mul f.a).const_add (1/f.s.R+f.s.δ)).add_const (6*f.s.δ)
  have h₂ := (h.leak_limit.add_const (2*f.s.δ)).add_const (exp (-3/(8*f.s.δ)))
  have H := h₁.add ((((h.leak_limit.const_mul (f.U:ℝ)).add h₂).add h₂).add h.screen_limit)
  simp only [mul_zero,add_zero,zero_add,mul_one_div] at H
  exact H

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.leak_limit
#print axioms Traffic.V2.Dyadic.Family.Valid.coverage_limit
