import EndAverage

/-! It remains to bound the two mixed payments and the nearby
part of the pinned payment. The endpoint estimate carries no factor
proportional to the number of sites. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Finset Schedule DyadLaw
variable {d : Data} (a : Scale d) (F : Profile d.g.m → Profile d.g.m)
    (r : ℝ) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (z : ℤ) (p : ℕ)

def Scale.mixedLine :=
  let A := a.linePanel w x i z
  A.crossing F (d.massLine w i z) p d.donor +
    log (d.δ/(8*r)) * A.drop F (d.eventWeight (d.speedIndex w) i z) p
      (a.parentLevel w x i z)

def Scale.mixedCost :=
  ∑ i ∈ d.sites, ∑ z ∈ d.stamps (d.speedIndex w), d.siteWeight w i x z *
    a.mixedLine F r w x i z p

variable {F r w x p}

theorem Scale.sum_post (hF : Charges d.g F)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hc : 1 < d.clip*d.C.ν) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ) :
    log (d.δ/(8*r)) * a.ownLines F w x ≤ a.endCost F w x p + a.mixedCost F r w x p := by
  unfold ownLines endCost mixedCost
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
  rw [← mul_add]
  exact a.line_post hF hχ hc hw hx hτ hr hp i z

theorem Scale.transfer_mean (hF : Charges d.g F)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hc : 1 < d.clip*d.C.ν) (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) :
    log (d.δ/(8*r)) * d.draw.dist.avg (fun u => a.ownLines F u.1 u.2) ≤
      d.draw.dist.avg (fun u => (PinMass.natLaw d.sizes.ht hτ).avg (a.endCost F u.1 u.2)) +
      d.draw.dist.avg (fun u => (PinMass.natLaw d.sizes.ht hτ).avg (a.mixedCost F r u.1 u.2)) := by
  rw [← Law.scale, ← Law.add]
  apply Law.mono
  intro u hu
  obtain ⟨hw,hx⟩ := mem_sigma.mp hu
  rw [← Law.add, ← (PinMass.natLaw d.sizes.ht hτ).const
    (log (d.δ/(8*r)) * a.ownLines F u.1 u.2)]
  exact Law.mono _ fun _ hp => a.sum_post hF hχ hc hw hx hτ hr hp

variable {K J L : ℕ} {b t c A : ℝ}

theorem Scale.own_mean (hF : Charges d.g F) (hf : fineClock d.C) (hs : d.screens K J)
    (m : d.MarginsOK K J L c b t) (ho : d.OffsetRange A) (hK : A+1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ)
    (he : d.screen.high = d.hot) (hm : d.C.ν ≤ d.C.τ/100)
    (hκ : 1/d.δ^2 ≤ d.κ) (hc : 2 < d.clip*d.C.ν)
    (hh : 0 < d.η) (hm' : d.g.m * d.C.ν ≤ d.δ^2) (hc' : 1 - log r < d.clip*d.C.ν) :
    log (d.δ/(8*r)) * d.draw.dist.avg (fun u => a.ownLines F u.1 u.2) ≤
      2 * (d.upperBudget K L t + (d.pinBudget K L t r +
        d.draw.dist.avg (fun u => d.pinNear ⟨fun _ => 0,F⟩ u.1 u.2 hτ))) +
      d.draw.dist.avg (fun u => (PinMass.natLaw d.sizes.ht hτ).avg (a.mixedCost F r u.1 u.2)) := by
  refine (a.transfer_mean hF hχ (by linarith) hτ hr).trans (add_le_add ?_ le_rfl)
  refine (a.end_mean hF.toTests hf hs m ho hK hχ hτ hr).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (d.pin_mean hF.toTests hf hs m he hτ
    (by linarith [d.hs]) hm hκ hc hh hm' hc')) (by norm_num)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.sum_post
#print axioms Traffic.V2.Dyadic.Data.Scale.transfer_mean
#print axioms Traffic.V2.Dyadic.Data.Scale.own_mean
