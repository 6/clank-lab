import OuterBudgets
import ScreenTails

/-! The cap kills the chance of a very high site. The
anchor length is chosen last and can be arbitrarily large. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
theorem choose_U {β : ℝ} (hb : 0 < β) :
    ∃ U : ℕ, 16 ≤ U ∧ 2^8 * exp (-β*log U*3/4) < 1 := by
  obtain ⟨u,hu⟩ := exists_nat_gt (exp (4*log (2^8)/ (3*β)))
  let U := max 16 u
  have hU : 16 ≤ U := le_max_left ..
  have h : exp (4*log (2^8)/(3*β)) < U :=
    hu.trans_le (Nat.cast_le.mpr (le_max_right ..))
  have h₀ := (exp_pos _).trans h
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 3*β)).mp ((lt_log_iff_exp_lt h₀).mpr h)
  have h₂ : log ((2:ℝ)^8) + (-β*log U*3/4) < 0 := by
    rw [show log ((2:ℝ)^8) + -β*log U*3/4 = (4*log ((2:ℝ)^8)-log U*(3*β))/4 by ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h₁) (by norm_num)
  refine ⟨U,hU,?_⟩
  have ht := exp_lt_one_iff.mpr h₂
  rwa [exp_add,exp_log (by positivity)] at ht

theorem choose_family {ε : ℝ} (he : 0 < ε) : ∃ f : Family, f.Valid ε := by
  obtain ⟨s,hs,h₀⟩ := Shape.initial he
  have hh : s.Budget ε 0 0 := by
    refine ⟨?_,h₀⟩
    simp only [Shape.direct,Shape.factor,Shape.rate,mul_zero,zero_mul,zero_div,add_zero]
    exact he
  obtain ⟨P,hP,h₁⟩ := hh.chooseP
  obtain ⟨β,hb,h₂⟩ := h₁.chooseBeta P
  obtain ⟨U,hU,hhU⟩ := choose_U hb
  obtain ⟨S,hS,h₃⟩ := h₂.chooseS U
  have hq := quiet_bounds hs
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).const_mul ((2:ℝ)^(2*S))
  rw [mul_zero] at H
  obtain ⟨j,hj⟩ := (H.eventually_lt_const zero_lt_one).exists
  exact ⟨⟨s,P,β,U,S,j⟩,hs,hP,hb,hU,hS,hhU,hj,h₃.1,h₃.2⟩

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.choose_U
#print axioms Traffic.V2.Dyadic.Family.choose_family
