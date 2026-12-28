import Decay

/-! The last fixed and eventually valid side conditions. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology

namespace Valid
variable {f : Family} {ε : ℝ} (h : f.Valid ε)
include h

theorem kappa : ∀ᶠ i in atTop, (f.plan i).γ ≤ (f.plan i).κ := by
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/f.s.δ^2/f.B))
  filter_upwards [H] with i hi
  change 1/f.s.δ^2 ≤ f.B*i
  rw [mul_comm]
  exact (div_le_iff₀ h.B_pos).mp hi

theorem cost_nn : 0 ≤ f.v := by
  refine log_nonneg ?_
  have h₁ := one_le_pow₀ h.growth.le (n := 4)
  linarith only [h₁]

theorem power : ∀ᶠ i in atTop,
    let p := f.plan i
    (1-min 1 (p.floor/(2*p.c))) ^ (p.W/2) ≤ 1/2 := by
  let x := (f.plan 0).floor/(2*(f.plan 0).c)
  have hx : 0 < x := by
    have hr := h.shape.hr
    change 0 < f.s.r/8 * exp (-f.s.δ/4-f.v) / (2*(f.s.r/8))
    positivity
  have h₁ := sub_nonneg.mpr (min_le_left (1:ℝ) x)
  have h₂ : 1-min 1 x < 1 := sub_lt_self _ (lt_min zero_lt_one hx)
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂
  filter_upwards [H.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi
  change (1-min 1 x)^(2*i/2) ≤ 1/2
  rw [Nat.mul_div_cancel_left _ (by decide)]
  exact hi.le

end Valid

theorem prefix_size (f : Family) (i : ℕ) :
    ((f.plan i).D:ℝ) ≤ (f.plan i).ρ*(f.plan i).m := by
  have hR := f.s.R_pos
  have he := f.E_pos
  rw [f.D_eq,f.m_eq]
  change f.E^i ≤ 1/f.s.R * _
  field_simp
  linarith only [pow_pos he i]

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.kappa
#print axioms Traffic.V2.Dyadic.Family.Valid.cost_nn
#print axioms Traffic.V2.Dyadic.Family.Valid.power
#print axioms Traffic.V2.Dyadic.Family.prefix_size
