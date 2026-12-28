import PairBudget
import NearReplay
import EdgeCharge
import NearTime

/-! Isolate the mesh ratio in all payments per clock stamp.
The remaining factors are fixed before the grid is refined. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Real

def pinRate (δ r : ℝ) := (3/r * (1/r)) / (PinMass.c δ r/5)

def mixRate (δ r : ℝ) :=
  (2 * (1/δ^2) * (1/r) + log (δ/(8*r)) * (2 * (1/δ^2) / δ^3 * (1/r))) /
    ((PinMass.c δ r/5) * (PinMass.c δ r/5))

def duration (δ r : ℝ) := |log (1-2*δ) - (log r - δ^2)| + 1

namespace Data
variable (d : Data) (r : ℝ)

theorem pinRate_eq : d.pinFactor r = pinRate d.δ r := by
  rw [pinFactor,pinRate,payRate]
  rw [show 3*d.C.τ/r * (1/r) = d.C.τ * (3/r * (1/r)) by ring,
    show d.C.τ/5 * PinMass.c d.δ r = d.C.τ * (PinMass.c d.δ r/5) by ring]
  exact mul_div_mul_left _ _ d.sizes.ht.ne'

theorem mixRate_eq : d.mixedFactor r = d.C.ν/d.C.τ * mixRate d.δ r := by
  let A := 2 * (1/d.δ^2) * (1/r) +
    log (d.δ/(8*r)) * (2 * (1/d.δ^2) / d.δ^3 * (1/r))
  let B := PinMass.c d.δ r/5
  have hx : d.crossFee * (1/r) + log (d.δ/(8*r)) * (d.dropFee * (1/r)) =
      d.C.τ * (d.C.ν * A) := by unfold crossFee dropFee A; ring
  have hy : d.payRate r * d.payRate r = d.C.τ * (d.C.τ * (B*B)) := by
    unfold payRate B
    ring
  rw [mixedFactor,hx,hy,mul_div_mul_left _ _ d.sizes.ht.ne']
  exact (div_mul_div_comm d.C.ν d.C.τ A (B*B)).symm

theorem span_le (hν : d.C.ν ≤ 1) : d.span ≤ duration d.δ d.δ :=
  add_le_add le_rfl hν

theorem nearSpan_le (hν : d.C.ν ≤ 1) : d.nearSpan r ≤ duration d.δ r :=
  add_le_add le_rfl hν

theorem Scale.edge_eq {d : Data} (a : Scale d) :
    a.params.edgeFee = d.C.ν/d.C.τ * (4*exp 2) := by
  change 4*exp 2*d.C.ν/d.C.τ = _
  ring

end Data
end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Data.pinRate_eq
#print axioms Traffic.V2.Dyadic.Data.mixRate_eq
#print axioms Traffic.V2.Dyadic.Data.Scale.edge_eq
