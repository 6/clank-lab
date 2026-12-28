import ReplayGrid
import DonorLevel

/-! The pin is drawn uniformly from a short interval of heights.
After the pin starts, every one of these heights can be restored
by drawing one offset at the affected site. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Finset
variable {d : Data} {a : Scale d} {K J p : ℕ} {r T : ℝ}

def pinFactor (d : Data) (r : ℝ) :=
  (3*d.C.τ/r * (1/r)) / d.payRate r

theorem pinFactor_pos (hr : 0 < r) : 0 < d.pinFactor r :=
  div_pos (mul_pos (div_pos (mul_pos (by norm_num) d.sizes.ht) hr)
    (one_div_pos.mpr hr)) (d.payRate_pos r)

namespace Scale.Replay
variable (H : a.Replay K J r)

include H in
theorem pin_interior (hl : log (2*r) ≤ T) (hu : T ≤ Schedule.h d.C)
    (hp : p ∈ PinMass.levels r d.C.τ) : d.Interior r T p := by
  obtain ⟨hf,h₁⟩ := (PinMass.mem_levels d.sizes.ht H.step).mp hp
  have hp' : 2 ≤ p := by
    suffices (2:ℝ) ≤ p by exact_mod_cast this
    apply le_of_mul_le_mul_right _ d.sizes.ht
    linarith only [hf,H.step,d.sizes.ht]
  refine ⟨hp',(d.donor_pin H.step H.small hp).2.1.trans d.donor_band.2.2,
    hu,hf,?_⟩
  have he := log_le_log (H.pos.trans_le hf) (show p*d.C.τ ≤ 2*r by linarith [H.pos])
  have hn := (Band.roundedLog_bounds d.sizes.hν (p*d.C.τ)).2
  have hs : d.δ^2 ≤ 1/8 := by nlinarith [d.hd,d.hs]
  have hv : d.C.ν ≤ d.δ^2 := d.sizes.mesh
  unfold Ramp.X
  nlinarith only [he,hl,hn,hv,d.hd,d.hs,mul_le_mul_of_nonneg_right hs d.hd.le]

theorem pin_avg (hl : log (2*r) ≤ T) (hu : T ≤ Schedule.h d.C)
    (D G : ℕ → ℝ) (hd : ∀ p, 0 ≤ D p) (hg : ∀ c ∈ d.P.S, 0 ≤ G c)
    (h : ∀ p ∈ PinMass.levels r d.C.τ, d.Interior r T p →
      ∀ c ∈ d.replay T p, D p ≤ 1/r * G c) :
    (PinMass.natLaw d.sizes.ht H.step).avg D ≤ d.pinFactor r * d.P.avg G := by
  let R := 3*d.C.τ/r * (1/r)
  let P := PinMass.natLaw d.sizes.ht H.step
  have hR : 0 ≤ R := (mul_pos (div_pos (mul_pos (by norm_num) d.sizes.ht) H.pos)
    (one_div_pos.mpr H.pos)).le
  rw [pinFactor,div_mul_eq_mul_div,le_div_iff₀ (d.payRate_pos r),mul_comm]
  change d.payRate r * ∑ p ∈ PinMass.levels r d.C.τ, P.μ p * D p ≤ R * d.P.avg G
  have hmul : R * d.P.avg G = d.P.avg (fun c => R * G c) := by
    rw [Law.avg,Law.avg,mul_sum]
    exact sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [hmul]
  apply d.P.price_cells (d.payRate_pos r).le
    (fun c => a.params.clockLevel true T (d.C.X c)) _ _ (fun c hc => mul_nonneg hR (hg c hc))
  intro p hp _
  have hi := H.pin_interior hl hu hp
  refine ⟨d.replay T p,hi.replay_mass H.pos H.tail H.clip H.low H.narrow H.mesh,?_⟩
  intro c hc
  refine ⟨(mem_filter.mp hc).1,hi.clock a true H.mesh hc,?_⟩
  rw [show R = 3*d.C.τ/r * (1/r) from rfl,mul_assoc]
  exact mul_le_mul (PinMass.nat_weight_le d.sizes.ht H.step p)
    (h p hp hi c hc) (hd p) (div_pos (mul_pos (by norm_num) d.sizes.ht) H.pos).le

end Scale.Replay
end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.pin_interior
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.pin_avg
