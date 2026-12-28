import SortLimit
import StripLimit

/-! The limiting prices of the two tests use the same family. -/
namespace Traffic.V2.Dyadic.Family
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology

namespace Valid
variable {f : Family} {ε : ℝ} (h : f.Valid ε)
include h

theorem direct_limit : Tendsto (fun i => (f.plan i).direct) atTop
    (𝓝 (f.s.direct (1/f.P) f.Y)) :=
  ((h.factor_limit (2*exp 4)).mul h.sort_limit).add
    (h.rate_limit (4*exp 2) (duration f.s.δ f.s.r))

theorem own_limit : Tendsto (fun i => (f.plan i).own) atTop
    (𝓝 (f.s.own (1/f.P) f.Y)) := by
  have ht := (h.start_limit.add
    ((h.factor_limit (3 / (PinMass.c f.s.δ f.s.r * f.s.r))).mul h.sort_limit)).add
      (h.rate_limit (4*exp 2*pinRate f.s.δ f.s.r) (duration f.s.δ f.s.r))
  have H := (((h.risk_buffer.const_add (Data.base f.s.t)).add ht).const_mul 2).add
    (h.rate_limit (mixRate f.s.δ f.s.r) (duration f.s.δ f.s.δ))
  rw [add_zero] at H
  exact H

end Valid

end
end Traffic.V2.Dyadic.Family

#print axioms Traffic.V2.Dyadic.Family.Valid.direct_limit
#print axioms Traffic.V2.Dyadic.Family.Valid.own_limit
