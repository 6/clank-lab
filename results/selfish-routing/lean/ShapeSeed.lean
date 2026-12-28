import Family

/-! First make the missed mass small. Then choose r
so the fixed part of the own-price payment fits the budget.
This part is independent of r. -/
namespace Traffic.V2.Dyadic.Shape
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable {ε : ℝ}

theorem far_small {d : ℝ} (hd : 0 < d) :
    exp (-3/(8*d)) ≤ 8*d/3 := by
  have ha : 3/(8*d) ≤ exp (3/(8*d)) := by linarith only [add_one_le_exp (3/(8*d))]
  rw [neg_div,exp_neg,show 8*d/3 = (3/(8*d))⁻¹ by rw [inv_div]]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr ha

theorem initial (he : 0 < ε) : ∃ s : Shape, s.Valid ε ∧ s.own 0 0 < s.goal ε := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((recip_index.eventually_lt_const (show (0:ℝ) < 1/100 by norm_num)).and
    (recip_index.eventually_lt_const (show 0 < ε/64 by positivity)))).exists
  let d := 1/(a:ℝ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨z,hz⟩ := ((Subexp.decay (Subexp.const 1) (show (1:ℝ) < 2^2 by norm_num)).eventually_lt_const
    (show 0 < ε/4 by positivity)).exists
  have hR : 1/(2:ℝ)^(2*z) < ε/4 := by rw [pow_mul]; exact hz
  let w : Shape := ⟨d,z,1⟩
  let L := 2*(Data.base w.t+w.start)
  let b := max 1 (L/ε+1)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hL : L < b*ε := (div_lt_iff₀ he).mp
    (lt_of_lt_of_le (lt_add_one _) (le_max_right ..))
  let r := d/(8*exp b)
  let s : Shape := ⟨d,z,r⟩
  have hr : 0 < r := by unfold r; positivity
  have heq : d/(8*r) = exp b := by unfold r; field_simp
  have hg : 8*r < d := (one_lt_div (by positivity)).mp
    (by rw [heq]; exact one_lt_exp_iff.mpr hb)
  have hc : s.coverage < ε := by
    change 1/(2:ℝ)^(2*z)+d+6*d+(2*d+exp (-3/(8*d))+(2*d+exp (-3/(8*d)))) < ε
    change d < ε/64 at ha₂
    linarith only [far_small hd,hR,ha₂,he]
  refine ⟨s,⟨hd,ha₁.le,⟨a,ha,?_⟩,hr,hg,hc⟩,?_⟩
  · change 1/(a:ℝ)*a = 1
    field_simp
  have e : s.own 0 0 = L := by
    simp only [own,factor,rate,mul_zero,zero_mul,zero_div,add_zero]
    rfl
  rw [e]
  change L < log (d/(8*r))*ε
  rw [heq,log_exp]
  exact hL

end
end Traffic.V2.Dyadic.Shape

#print axioms Traffic.V2.Dyadic.Shape.far_small
#print axioms Traffic.V2.Dyadic.Shape.initial
