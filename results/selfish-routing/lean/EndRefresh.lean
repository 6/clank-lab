import LinePost
import PinRow

/-! Expand the exact finite key masses again for the two boundary
terms. This puts the two evaluations on the original event list. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Function DyadLaw
open scoped Classical
variable {d : Data} (a : Scale d) (F : Profile d.g.m → Profile d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (z : ℤ) (p l : ℕ)

def endsAt :=
  keep d.C (d.B w) x (i,l) * (2*d.C.τ *
    (max (F (pinRow d.C (d.B w) x (i,l) (pred i,d.donor)) (pred i)) 0 +
    max (-F (pinRow d.C (d.B w) x (i,l) (pred i,p)) (pred i)) 0))

def Scale.edgeAt :=
  let A := a.linePanel w x i z
  2 * (d.C.τ * d.massLine w i z l) *
    (max (A.I F d.donor (l-1)) 0 + max (-A.I F p (l-1)) 0)

def Scale.ends :=
  let A := a.linePanel w x i z
  A.top F (d.massLine w i z) d.donor + A.bottom F (d.massLine w i z) p

theorem Scale.ends_sum :
    a.ends F w x i z p = ∑ l ∈ Icc 2 d.C.L, a.edgeAt F w x i z p l := by
  let A := a.linePanel w x i z
  change (∑ q ∈ Ico 1 d.C.L, 2 * (d.C.τ * d.massLine w i z (q+1)) *
      max (A.I F d.donor q) 0) +
    (∑ q ∈ Ico 1 d.C.L, 2 * (d.C.τ * d.massLine w i z (q+1)) *
      max (-A.I F p q) 0) = _
  rw [← sum_add_distrib]
  apply sum_bij (fun q _ => q+1)
  · intro q hq
    simp only [mem_Ico,mem_Icc] at *
    omega
  · intro q _ u _ h
    omega
  · intro l hl
    simp only [mem_Icc] at hl
    exact ⟨l-1,mem_Ico.mpr (by omega),by omega⟩
  · intro q _
    rw [← mul_add]
    rfl

variable {w i l}

theorem Scale.panel_pin (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hi : i ∈ d.sites) (hl : l ∈ Icc 2 d.C.L) (u : ℕ)
    (hn : ¬Schedule.skip d.C (d.B w) i)
    (hy : d.windowAt w i (d.keyAt (d.speedIndex w) (i,l) u)) :
    pinRow d.C (d.B w) (update x i u) (i,l) (pred i,p) =
    (a.linePanel w x i (d.keyAt (d.speedIndex w) (i,l) u)).row p (l-1) := by
  have hi' : i ≠ pred i := Fin.ne_of_val_ne (by have := pred_adjacent hn; omega)
  rw [pinRow,a.line_row_eq hf hw hi hl u rfl hy,lineRow]
  exact update_comm hi' _ _ _

theorem Scale.edge_refresh (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hi : i ∈ d.sites) (hl : l ∈ Icc 2 d.C.L) :
    d.P.avg (fun u => endsAt (d := d) F w (update x i u) i p l) =
      ∑ z ∈ d.stamps (d.speedIndex w), d.siteWeight w i x z * a.edgeAt F w x i z p l := by
  let G (z : ℤ) := d.siteWeight w i x z * (2*d.C.τ *
    (max ((a.linePanel w x i z).I F d.donor (l-1)) 0 +
      max (-(a.linePanel w x i z).I F p (l-1)) 0))
  have he : (i,l) ∈ d.labels := mem_product.mpr ⟨mem_univ _,hl⟩
  refine Eq.trans ?_ ((d.keyMass_avg (d.speedIndex w) he G).trans ?_)
  · apply congrArg (Law.avg _)
    funext u
    rw [endsAt,keep_refresh]
    dsimp only [G]
    by_cases hv : d.siteWeight w i x (d.keyAt (d.speedIndex w) (i,l) u) = 0
    · simp only [hv, mul_zero, zero_mul]
    obtain ⟨hn,hy,_⟩ := siteWeight_ne hv
    rw [a.panel_pin x d.donor hf hw hi hl u hn hy, a.panel_pin x p hf hw hi hl u hn hy,
      mul_assoc]
    rfl
  exact sum_congr rfl fun z _ => by unfold edgeAt G massLine; ring

theorem Scale.ends_refresh (hf : fineClock d.C) (hw : w ∈ d.Q.S) (hi : i ∈ d.sites) :
    d.offsets.avg (fun x => ∑ l ∈ Icc 2 d.C.L, endsAt (d := d) F w x i p l) =
      d.offsets.avg (fun x => ∑ z ∈ d.stamps (d.speedIndex w),
        d.siteWeight w i x z * a.ends F w x i z p) := by
  unfold offsets
  rw [d.P.refresh i]
  apply congrArg (Law.avg _)
  funext y
  rw [d.P.linear (Icc 2 d.C.L) (fun l u => endsAt (d := d) F w (update y i u) i p l)]
  simp only [a.ends_sum, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ hl => a.edge_refresh F y p hf hw hi hl

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.panel_pin
#print axioms Traffic.V2.Dyadic.Data.Scale.ends_refresh
