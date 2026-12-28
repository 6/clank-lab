import Decay

/-! Multiplying the strip width by i and dividing the
row coefficient by i leaves two finite limits. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable (f : Family)

theorem width (i : ℕ) : (2:ℝ)^(f.plan i).N = 2^f.s.z*(2^f.S)^i := by
  exact (pow_add (2:ℝ) f.s.z (f.S*i)).trans (by rw [pow_mul])

theorem slope_limit : Tendsto (fun i : ℕ => (f.plan i).main/i) atTop
    (𝓝 (8*f.B+8*f.s.X f.U)) := by
  refine (linear_ratio _ 8).congr' (Eventually.of_forall fun i => ?_)
  change _ = (2*(4*(f.B*i)+4)+4*f.s.X f.U*((2*i:ℕ):ℝ))/i
  push_cast
  ring

variable {f} {ε : ℝ} (h : f.Valid ε)
namespace Valid
include h

theorem half_width : 1 < (2:ℝ)^f.S :=
  one_lt_pow₀ (by norm_num) h.step.ne'

theorem rounding (g : ℕ → ℝ) (hg : Subexp g) :
    Tendsto (fun i => g i / 2^(f.plan i).N) atTop (𝓝 0) := by
  have H := (Subexp.decay hg h.half_width).div_const (2^f.s.z)
  rw [zero_div] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [f.width]
  ring

theorem strip : Tendsto (fun i : ℕ => stripRate (f.plan i).N (f.plan i).K (f.plan i).η*i)
    atTop (𝓝 (8*f.a)) := by
  have H := (h.rounding (fun i => (12+(i:ℝ)^2)*i)
    (Subexp.mul (Subexp.add (Subexp.const _) (Subexp.pow Subexp.index 2)) Subexp.index)).const_add (8*f.a)
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  change _ = (8*(f.a/i)+(12+((i^2:ℕ):ℝ))/2^(f.plan i).N)*i
  push_cast
  field_simp

theorem coeff_limit : Tendsto (fun i : ℕ => (f.plan i).coeff/i)
    atTop (𝓝 (12*(8*f.B+8*f.s.X f.U)*(2*f.s.C))) := by
  have H := ((f.slope_limit.const_mul 12).mul h.funds).add (recip_index.const_mul 2)
  rw [mul_zero,add_zero] at H
  refine H.congr' (Eventually.of_forall fun i => ?_)
  unfold Plan.coeff
  ring

theorem prod_limit : Tendsto (fun i => stripRate (f.plan i).N (f.plan i).K (f.plan i).η *
    (f.plan i).coeff) atTop (𝓝 f.Y) := by
  have H := h.strip.mul h.coeff_limit
  have he : 8*f.a*(12*(8*f.B+8*f.s.X f.U)*(2*f.s.C)) = f.Y := by
    have hS := h.scale_pos
    unfold a B Y Shape.cost
    field_simp
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  field_simp

theorem rate_limit (F t : ℝ) : Tendsto (fun i => (f.plan i).rate F t)
    atTop (𝓝 (f.s.rate f.Y F t)) := by
  refine (h.prod_limit.const_mul (F*t*exp 1*f.s.R)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  unfold Plan.rate payment
  rw [f.n_eq,f.D_eq,mul_div_cancel_right₀ _ (pow_ne_zero _ f.E_pos.ne'),mul_assoc (F*t*exp 1*f.s.R)]

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.strip
#print axioms Traffic.V2.Dyadic.Family.Valid.prod_limit
#print axioms Traffic.V2.Dyadic.Family.Valid.rate_limit
