import EndSite

/-! Sum over predecessors, then average the upper and lower bounds.
The same pin can be used for all sites by linearity. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw
open scoped Classical
variable {d : Data} (a : Scale d) (F : Profile d.g.m → Profile d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (p : ℕ)

def Scale.endCost :=
  ∑ i ∈ d.sites, ∑ z ∈ d.stamps (d.speedIndex w), d.siteWeight w i x z * a.ends F w x i z p

def endsTotal (d : Data) (F : Profile d.g.m → Profile d.g.m) (w : DyadLaw.Sample)
    (x : Fin d.g.m → ℕ) (p : ℕ) :=
  ∑ i ∈ d.sites, ∑ l ∈ Icc 2 d.C.L, endsAt (d := d) F w x i p l

variable {Y : Prices d.g.m} {K J L : ℕ} {b t c A r : ℝ} {w x p}

theorem Scale.end_average (hf : fineClock d.C) (hw : w ∈ d.Q.S) (R : Law ℕ) :
    d.offsets.avg (fun x => R.avg (a.endCost F w x)) =
      d.offsets.avg (fun x => R.avg (d.endsTotal F w x)) := by
  rw [Law.exchange,Law.exchange d.offsets]
  apply congrArg (Law.avg _)
  funext p
  unfold endsTotal endCost
  rw [d.offsets.linear d.sites (fun i x => ∑ z ∈ d.stamps (d.speedIndex w),
    d.siteWeight w i x z * a.ends F w x i z p),
    d.offsets.linear d.sites (fun i x => ∑ l ∈ Icc 2 d.C.L, endsAt (d := d) F w x i p l)]
  exact sum_congr rfl fun i hi => (a.ends_refresh F p hf hw hi).symm

include a in
theorem Scale.end_sum (ht : Tests d.g Y) (hf : fineClock d.C) (hs : d.screens K J)
    (m : d.MarginsOK K J L c b t) (ho : d.OffsetRange A) (hK : A+1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ) :
    d.endsTotal Y.price w x p ≤
      2*((∑ i, d.upperAt Y K L b t x i) + ∑ i, d.pinPeak Y w x i r p) := by
  refine le_trans (sum_le_sum fun i hi =>
    a.ends_site ht hf hs m ho hK hχ hw hx hi hτ hr hp) ?_
  rw [← mul_sum, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (sum_pred_le d (fun i => d.upperAt Y K L b t x i + d.pinPeak Y w x i r p)
      (fun i => add_nonneg (d.upper_nn ht m x i) (d.pinPeak_nn Y w x i r p))) (by norm_num)

theorem Scale.end_mean (ht : Tests d.g Y) (hf : fineClock d.C) (hs : d.screens K J)
    (m : d.MarginsOK K J L c b t) (ho : d.OffsetRange A) (hK : A+1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u)) (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) :
    d.draw.dist.avg (fun u => (PinMass.natLaw d.sizes.ht hτ).avg (a.endCost Y.price u.1 u.2)) ≤
      2*(d.upperBudget K L t + d.draw.dist.avg (fun u => d.pinTotal Y u.1 u.2 hτ)) := by
  let R := PinMass.natLaw d.sizes.ht hτ
  rw [Draw.dist, Law.joint_avg, Law.joint_avg]
  change d.Q.avg (fun w => d.offsets.avg (fun x => R.avg (a.endCost Y.price w x))) ≤
    2*(d.upperBudget K L t + d.Q.avg (fun w => d.offsets.avg (fun x => d.pinTotal Y w x hτ)))
  conv_rhs =>
    arg 2
    arg 1
    rw [← d.Q.const (d.upperBudget K L t)]
  rw [← Law.add, ← Law.scale]
  apply Law.mono
  intro w hw
  rw [a.end_average _ hf hw]
  refine le_trans (b := d.offsets.avg (fun x => 2*((∑ i, d.upperAt Y K L b t x i) +
    d.pinTotal Y w x hτ))) (d.offsets.mono ?_) ?_
  · intro x hx
    have h := R.mono (f := d.endsTotal Y.price w x) (g := fun p =>
      2*((∑ i, d.upperAt Y K L b t x i) + ∑ i, d.pinPeak Y w x i r p))
      (fun _ hp => a.end_sum ht hf hs m ho hK hχ hw hx hτ hr hp)
    rw [Law.scale,Law.add,Law.const,R.linear univ (fun i => d.pinPeak Y w x i r)] at h
    exact h
  rw [Law.scale,Law.add]
  exact mul_le_mul_of_nonneg_left (add_le_add (d.upper_total ht m) le_rfl) (by norm_num)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.end_average
#print axioms Traffic.V2.Dyadic.Data.Scale.end_mean
