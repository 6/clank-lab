import NearSums
import OwnBound

/-! Two scalar inequalities, independent of the prices, suffice
for the two price tests on this same draw. -/
namespace Traffic.V2.Dyadic.Data.Scale.Near
noncomputable section
open Real
variable {d : Data} {a : Scale d} {K J L W : ℕ} {c b t r v A ε : ℝ}

theorem own (H : a.Near K J r A)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v)
    (hc : 2 < d.clip*d.C.ν) (hh : 0 < d.η)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hr : 8*r < d.δ)
    (hε : 2*(d.upperBudget K L t + (d.pinBudget K L t r +
      a.nearBudget K L W t v r (a.params.edgeFee*d.pinFactor r))) +
      a.mixedBudget K L W t v r ≤ log (d.δ/(8*r)) * ε) : d.sample.Own ε :=
  H.toReplay.own m bw H.tick H.offsets H.inside hc hh hm hr
    (fun _ ht => H.caught ht m bw) hε

theorem later (H : a.Near K J r A)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v)
    (hh : 0 < d.η) (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ log d.δ)
    (hε : d.laterFee K L t + a.nearBudget K L W t v r a.params.edgeFee ≤ ε) :
    d.sample.Later ε := by
  have h := d.later_of_near H.fine H.short m.shrink hh H.high H.inside hk H.offsets ht
    (fun _ hp => H.sent hp.toTests m bw)
  exact fun P hp => (h P hp).trans hε

end
end Traffic.V2.Dyadic.Data.Scale.Near

#print axioms Traffic.V2.Dyadic.Data.Scale.Near.own
#print axioms Traffic.V2.Dyadic.Data.Scale.Near.later
