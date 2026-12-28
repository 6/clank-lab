import RareLimit

/-! Each tail probability must beat the full number
of sites, including the prefix. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable {s : Shape}

theorem quiet_bounds {ε : ℝ} (h : s.Valid ε) : 0 ≤ s.quiet ∧ s.quiet < 1 := by
  have hp := Offsets.anchorBound_pos h.hd
  have hd := h.hd
  have ha : exp (-1/(4*s.δ)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  unfold Shape.quiet
  refine ⟨?_,by linarith only [hp]⟩
  unfold Offsets.anchorBound
  linarith only [ha,exp_pos (-1/(2*s.δ))]

variable (f : Family)

theorem thin_eq (i : ℕ) :
    exp (-20 * log (n (f.plan i).N)) = (f.s.R^20)⁻¹ * ((f.E^20)⁻¹)^i := by
  have hR := f.s.R_pos
  have hE := f.E_pos
  rw [f.n_eq,neg_mul,exp_neg,show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,
    exp_nat_mul,exp_log (by positivity),mul_pow,mul_inv,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem tilt (c q : ℝ) (hq : 0 ≤ q) (hl : f.E*q < 1) :
    Tendsto (fun i => (((f.plan i).m:ℝ)+c)*q^i) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg f.E_pos.le hq) hl
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hq
    ((le_mul_of_one_le_left hq h.growth.le).trans_lt hl)
  have T := (h₁.const_mul (1+f.s.R)).add (h₂.const_mul c)
  rw [mul_zero,mul_zero,add_zero] at T
  refine T.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [f.m_eq,mul_pow]
  ring

theorem high_one : f.E*f.high < 1 := by
  have ht : 0 < f.high := exp_pos _
  have hl : f.E ≤ f.E^4 := le_self_pow₀ h.growth.le (by decide)
  exact (mul_le_mul_of_nonneg_right hl ht.le).trans_lt h.high_small

theorem thin_one : f.E*(f.E^20)⁻¹ < 1 := by
  have hE := f.E_pos
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  exact lt_self_pow₀ h.growth (by decide)

theorem tail_limit : Tendsto (fun i => (f.plan i).m *
    ((f.plan i).tall + exp (-20 * log (n (f.plan i).N)))) atTop (𝓝 0) := by
  have hE := f.E_pos
  have H := (h.tilt 0 f.high (exp_pos _).le h.high_one).add
    ((h.tilt 0 ((f.E^20)⁻¹) (by positivity) h.thin_one).const_mul ((f.s.R^20)⁻¹))
  rw [mul_zero,add_zero] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [f.high_eq,f.thin_eq]
  ring

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.quiet_bounds
#print axioms Traffic.V2.Dyadic.Family.Valid.tilt
#print axioms Traffic.V2.Dyadic.Family.Valid.tail_limit
