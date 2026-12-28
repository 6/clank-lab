import PairBudget

/-! Sufficient scalar inequality for the own price. The only price
hypothesis left here is a bound on the nearby pinned changes. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule
variable {d : Data} {a : Scale d} {K J L W : ℕ} {c b t r v A ε P : ℝ}

theorem MarginsOK.shrink (m : d.MarginsOK K (J+5) L c b t) :
    d.MarginsOK K J L c b t := by
  refine ⟨m.fit,m.width,m.bc,m.ca,m.at',m.top,m.gc,m.ga,m.gt,?_,?_,m.gap,m.small,m.fine⟩
  · have h := m.slack
    push_cast at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) d.T.U]
  · have h := m.pay
    push_cast at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) d.T.U]

theorem Scale.Replay.own (H : a.Replay K J r)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v) (hf : a.fineTick)
    (ho : d.OffsetRange A) (hK : A+1 < d.clip*d.C.ν) (hc : 2 < d.clip*d.C.ν)
    (hh : 0 < d.η) (hm : d.g.m * d.C.ν ≤ d.δ^2) (hr : 8*r < d.δ)
    (hp : ∀ Y, Tests d.g Y →
      d.draw.dist.avg (fun u => d.pinNear Y u.1 u.2 H.step) ≤ P)
    (hε : 2*(d.upperBudget K L t + (d.pinBudget K L t r + P)) + a.mixedBudget K L W t v r ≤
      log (d.δ/(8*r)) * ε) : d.sample.Own ε := by
  apply a.own_of_lines H.fine
  intro F hF
  have h := a.own_mean hF H.fine H.short m.shrink ho hK H.cutoff H.step H.small H.high
    H.mesh H.tail hc hh hm H.low
  have hl := log_pos ((one_lt_div (mul_pos (by norm_num) H.pos)).mpr hr)
  have hu := h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl (hp _ hF.toTests)))
      (by norm_num)) (H.mixed_mean hF.toTests m bw hf)).trans hε)
  have h' := le_of_mul_le_mul_left hu hl
  rw [Draw.dist,Law.joint_avg] at h'
  exact h'

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.MarginsOK.shrink
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.own
