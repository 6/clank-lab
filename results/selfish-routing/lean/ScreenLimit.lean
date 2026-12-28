import ScreenTails

/-! The numerator of the short-interval bound tends to
one. Both denominators beat the number of intervals. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable (f : Family)
def bump (i : ℕ) := (f.price-1)*exp (-(f.B*i)*f.s.δ*3/4)

theorem pay_eq (i : ℕ) :
    (((f.plan i).m:ℝ)+1) *
      ((1 + (f.price-1)*exp (-(f.B*i)*f.s.δ*3/4))^(i^2) / f.price^(i+1) +
        f.s.quiet^(f.j*i) / (1/2)^5) =
    (((f.plan i).m:ℝ)+1)*(f.price⁻¹)^i * (1+f.bump i)^(i^2) / f.price +
      (((f.plan i).m:ℝ)+1)*(f.s.quiet^f.j)^i / (1/2)^5 := by
  rw [pow_mul f.s.quiet,inv_pow,pow_succ f.price,bump]
  ring

namespace Valid
variable {f} {ε : ℝ} (h : f.Valid ε)
include h

theorem price_large : 1 ≤ f.price := by
  unfold price
  linarith only [h.growth]

theorem price_small : f.E*f.price⁻¹ < 1 := by
  have he := f.E_pos
  rw [price,← div_eq_mul_inv,div_lt_one (by positivity)]
  linarith only [h.growth]

theorem bump_limit : Tendsto (fun i : ℕ => ((i^2:ℕ):ℝ)*f.bump i) atTop (𝓝 0) := by
  have hd := h.shape.hd
  have hb := h.B_pos
  have H := Subexp.exp_decay (Subexp.mul (Subexp.pow Subexp.index 2) (Subexp.const (f.price-1)))
    (show -f.B*f.s.δ*3/4 < 0 by rw [neg_mul,neg_mul,neg_div]; exact neg_lt_zero.mpr (by positivity))
  refine H.congr' (Eventually.of_forall fun i => ?_)
  unfold bump
  push_cast
  ring_nf

theorem numerator : Tendsto (fun i : ℕ => (1+f.bump i)^(i^2)) atTop (𝓝 1) := by
  have H := h.bump_limit.rexp
  rw [exp_zero] at H
  have hn (i : ℕ) : 0 ≤ f.bump i := mul_nonneg (sub_nonneg.mpr h.price_large) (exp_pos _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun i => one_le_pow₀ (le_add_of_nonneg_right (hn i))) ?_
  intro i
  dsimp only
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (hn i))
    (by rw [add_comm]; exact add_one_le_exp _) _

theorem screen_limit : Tendsto (fun i => (f.plan i).screen) atTop (𝓝 0) := by
  have hp := h.price_large
  have h₁ := ((h.tilt 1 f.price⁻¹ (by positivity) h.price_small).mul h.numerator).div_const f.price
  have h₂ := (h.tilt 1 _ (pow_nonneg (quiet_bounds h.shape).1 f.j) h.anchor).div_const ((1/2:ℝ)^5)
  have H := h.tail_limit.add (h₁.add h₂)
  simp only [zero_mul,zero_div,add_zero] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← f.pay_eq]
  rfl

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.numerator
#print axioms Traffic.V2.Dyadic.Family.Valid.screen_limit
