import ClockBill

/-! A row bill proportional to the fine step, uniformly in the stage.
The rare event and the quadratic loss have separate allowances.
The conditions use only the largest block size. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real DyadLaw LevelWeights LevelWeights.Params

variable {d : Data} (a : Scale d) (K L W : ℕ) (t v : ℝ)

def Scale.coeff :=
  12 * a.params.mainRate W * d.funds K L t (d.markRisk K) + 2

structure Scale.BillOK : Prop where
  ordinary : 0 ≤ d.funds K L t (d.markRisk K)
  worst : 0 ≤ d.funds K L t 1
  rare : 12 * a.params.rareRate (n d.N) * a.fail (n d.N) W v * d.funds K L t 1 ≤ 1
  loss : (a.params.mainRate W + 2*a.params.rareRate (n d.N)) *
    (((n d.N : ℝ) + (n d.N : ℝ)^2)*a.params.charge (d.funds K L t 1)) ≤ d.g.s

variable {a K L W t v}

theorem Scale.BillOK.coeff_nn (H : a.BillOK K L W t v) : 0 ≤ a.coeff K L W t := by
  have := H.ordinary
  have := a.params.mainRate_nn W
  unfold coeff
  positivity

theorem Scale.BillOK.bill_le (H : a.BillOK K L W t v) (i : ℕ) :
    a.bill K L (k d.N i) W t v ≤ d.g.s * a.coeff K L W t := by
  have hk : k d.N i ≤ n d.N :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hr : a.params.rareRate (k d.N i) ≤ a.params.rareRate (n d.N) := by
    have := a.params.C_nn
    unfold rareRate
    gcongr
  have hm := a.params.mainRate_nn W
  have hs : 0 ≤ d.g.s := d.T.small_pos.le
  have hw := H.worst
  have hq := a.params.charge_nn hw
  have hn := a.params.rareRate_nn (n d.N)
  have hf : 0 ≤ a.fail (k d.N i) W v := by unfold fail exceptional; positivity
  have hd : a.fail (k d.N i) W v ≤ a.fail (n d.N) W v := by
    unfold fail exceptional
    gcongr
  have h1 : 12*a.params.rareRate (k d.N i) * a.fail (k d.N i) W v *
      d.funds K L t 1 ≤ 1 := le_trans (by gcongr) H.rare
  unfold bill coeff
  dsimp only
  refine (add_le_add le_rfl (le_trans ?_ H.loss)).trans ?_
  · gcongr
  · linarith only [mul_le_mul_of_nonneg_left h1 hs]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.BillOK.coeff_nn
#print axioms Traffic.V2.Dyadic.Data.Scale.BillOK.bill_le
