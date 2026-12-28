import StampOwn

/-! Group the whole own charge by site and integer stamp. The payment is
a sum with post-step weights, exactly as in the adjacent transfer. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Function DyadLaw
open scoped Classical
variable {d : Data} (a : Scale d) (P : Profile d.g.m → Profile d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (z : ℤ)

def Scale.signedLine :=
  ∑ l ∈ Icc 2 d.C.L, d.eventWeight (d.speedIndex w) i z l * a.lineStep P w x i z l

def Scale.ownLines :=
  ∑ i ∈ d.sites, ∑ z ∈ d.stamps (d.speedIndex w),
    d.siteWeight w i x z * a.signedLine P w x i z

variable {w i} {l : ℕ}

theorem Scale.refresh_term (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hi : i ∈ d.sites) (hl : l ∈ Icc 2 d.C.L) :
    d.P.avg (fun u => d.ownTerm P w (update x i u) (i,l)) =
      ∑ z ∈ d.stamps (d.speedIndex w), d.siteWeight w i x z *
        (d.eventWeight (d.speedIndex w) i z l * a.lineStep P w x i z l) := by
  let F (z : ℤ) := d.siteWeight w i x z * (l * d.C.τ * a.lineStep P w x i z l)
  have he : (i,l) ∈ d.labels := mem_product.mpr ⟨mem_univ _,hl⟩
  refine Eq.trans ?_ ((d.keyMass_avg (d.speedIndex w) he F).trans ?_)
  · apply congrArg (Law.avg _)
    funext u
    rw [ownTerm,keep_refresh]
    dsimp only [F]
    by_cases hv : d.windowAt w i (d.keyAt (d.speedIndex w) (i,l) u)
    · rw [a.line_step_eq P (x := x) hf hw hi hl u rfl hv, mul_assoc]
    simp [siteWeight,hv]
  exact sum_congr rfl fun z _ => by unfold eventWeight F; ring

theorem Scale.refresh_site (hf : fineClock d.C) (hw : w ∈ d.Q.S) (hi : i ∈ d.sites) :
    d.P.avg (fun u => ∑ l ∈ Icc 2 d.C.L, d.ownTerm P w (update x i u) (i,l)) =
      ∑ z ∈ d.stamps (d.speedIndex w), d.siteWeight w i x z * a.signedLine P w x i z := by
  rw [d.P.linear (Icc 2 d.C.L) (fun l u => d.ownTerm P w (update x i u) (i,l))]
  simp only [signedLine, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ hl => a.refresh_term P x hf hw hi hl

theorem Scale.sum_lines (hf : fineClock d.C) (hw : w ∈ d.Q.S) :
    d.offsets.avg (d.ownCost P w) = d.offsets.avg (a.ownLines P w) := by
  change d.offsets.avg (fun x => ∑ i ∈ d.sites, ∑ l ∈ Icc 2 d.C.L, d.ownTerm P w x (i,l)) =
    d.offsets.avg (fun x => ∑ i ∈ d.sites, ∑ z ∈ d.stamps (d.speedIndex w),
      d.siteWeight w i x z * a.signedLine P w x i z)
  rw [d.offsets.linear d.sites (fun i x => ∑ l ∈ Icc 2 d.C.L, d.ownTerm P w x (i,l)),
    d.offsets.linear d.sites (fun i x => ∑ z ∈ d.stamps (d.speedIndex w),
      d.siteWeight w i x z * a.signedLine P w x i z)]
  refine sum_congr rfl fun i hi => ?_
  unfold offsets
  rw [d.P.refresh i]
  apply congrArg (Law.avg _)
  exact funext fun x => a.refresh_site P x hf hw hi

theorem Scale.own_of_lines {ε : ℝ} (hf : fineClock d.C)
    (h : ∀ F, Charges d.g F →
      d.Q.avg (fun w => d.offsets.avg (a.ownLines F w)) ≤ ε) : d.sample.Own ε := by
  apply d.own_of_cost hf
  intro F hp
  rw [Draw.dist, Law.joint_avg]
  exact le_trans (d.Q.mono (fun _ hw => (a.sum_lines F hf hw).le)) (h F hp)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.refresh_term
#print axioms Traffic.V2.Dyadic.Data.Scale.sum_lines
#print axioms Traffic.V2.Dyadic.Data.Scale.own_of_lines
