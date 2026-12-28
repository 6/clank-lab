import CoverLimit
import ChooseFamily
import PlanBounds
import PriceLimit
import FitWindow

/-! One index works for every constraint at once. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology

namespace Valid
variable {f : Family} {ε : ℝ} (h : f.Valid ε)
include h

theorem good : ∀ᶠ i in atTop, (f.plan i).Good ε := by
  filter_upwards [eventually_ge_atTop 1,h.kappa,h.room,h.fit,h.large,h.power,
    h.rare_limit.eventually_lt_const zero_lt_one,h.buffer,
    h.coverage_limit.eventually_lt_const h.shape.cover,
    h.direct_limit.eventually_lt_const h.direct,
    h.own_limit.eventually_lt_const h.own] with i hi hk hr hf hl hp ht hb hc hd ho
  obtain ⟨hs,hy,hg⟩ := gaps hi hl
  have hi' : 0 < i := hi
  refine ⟨h.shape.hd,h.shape.small,h.shape.denom,h.shape.hr,h.shape.gap,?_,hk,h.cap,
    ?_,?_,hr,hf,?_,hs,hy,hg,?_,h.cost_nn,hp,ht.le,h.price_large,h.shape.hd.le,
    prefix_size f i,hb,hc,hd,ho⟩
  · exact div_pos h.a_pos (by exact_mod_cast hi' : 0 < (i:ℝ))
  · change 0 < 2^(2*f.S*i)
    positivity
  · change 1 ≤ f.s.z + f.S*i
    have := Nat.mul_pos h.step hi'
    omega
  · exact pow_pos hi' 2
  · exact Nat.mul_pos (by decide : 0 < 2) hi'

end Valid

theorem plans (ε : ℝ) (he : 0 < ε) : ∃ p : Plan, p.Good ε := by
  obtain ⟨f,hf⟩ := choose_family he
  obtain ⟨i,hi⟩ := hf.good.exists
  exact ⟨f.plan i,hi⟩

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.good
#print axioms Traffic.V2.Dyadic.Family.plans
