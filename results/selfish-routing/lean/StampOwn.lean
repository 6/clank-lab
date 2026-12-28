import StampRow
import KeyMass

/-! Refresh just the charged offset. Its whole effect now enters through
the integer stamp and its own cutoff. The other cutoff and the outside
screen are constant down a line of candidate charged levels. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule DyadLaw Function Curl Real
open scoped Classical
variable (d : Data) (w : DyadLaw.Sample) (i : Fin d.g.m)

def windowAt (z : ℤ) :=
  d.timeAt (d.speedIndex w) z i ∈ Set.Icc (log d.δ) (Schedule.h d.C - 2*d.δ^2)

def pairAllowed (x : Fin d.g.m → ℕ) :=
  d.C.R.ok {i, pred i} 4 x

def siteWeight (x : Fin d.g.m → ℕ) (z : ℤ) :=
  if ¬Schedule.skip d.C (d.B w) i ∧ d.windowAt w i z ∧ d.pairAllowed i x
  then d.C.χ (x (pred i)) else 0

variable {d} (a : Scale d) (P : Profile d.g.m → Profile d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (z : ℤ)

def Scale.baseRow : Profile d.g.m :=
  a.params.row d.T.D (d.B w).z
    ((a.frozen (k d.N w.1) (d.speedIndex w) i z).row x)

def Scale.lineRow (l : ℕ) : Profile d.g.m :=
  update (a.baseRow w x i z) i ((l:ℝ)*d.C.τ)

def Scale.lineStep (l : ℕ) :=
  P (a.lineRow w x i z l) i - P (a.lineRow w x i z (l-1)) i

variable {w i z x} {l : ℕ}

theorem pred_adjacent (hn : ¬Schedule.skip d.C (d.B w) i) : (pred i).val+1 = i.val := by
  have hd : d.C.D ≤ i.val := le_of_not_gt fun h => hn (Or.inl h)
  have hp : 0 < d.C.D := d.T.hD
  change i.val - 1 + 1 = i.val
  omega

theorem keep_refresh (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (l u : ℕ) :
    keep d.C (d.B w) (update x i u) (i,l) =
      d.C.χ u * d.siteWeight w i x (d.keyAt (d.speedIndex w) (i,l) u) := by
  have ho : d.pairAllowed i (update x i u) ↔ d.pairAllowed i x :=
    d.C.R.fixed (fun p hp => update_of_ne (fun he => hp (mem_insert.mpr (Or.inl he))) _ _) _
  simp only [keep, siteWeight, windowAt, keyAt_time _ _ _ x, update_self]
  by_cases hn : Schedule.skip d.C (d.B w) i
  · simp [hn]
  have hne : pred i ≠ i := Fin.ne_of_val_ne (by have := pred_adjacent hn; omega)
  unfold pairAllowed at ho ⊢
  rw [update_of_ne hne, ho]
  simp only [show d.C.δ = d.δ from rfl, mul_ite, mul_zero]

theorem Scale.line_row_eq (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hi : i ∈ d.sites) (hl : l ∈ Icc 2 d.C.L) (u : ℕ)
    (hz : z = d.keyAt (d.speedIndex w) (i,l) u)
    (hy : d.windowAt w i z) :
    beforeKey d.C (d.B w) (update x i u) (i,l) = a.lineRow w x i z (l-1) := by
  let e : Keys.Label d.g.m := (i,l)
  let v := update x i u
  have htime : d.timeAt (d.speedIndex w) z i = y d.C v e := by
    rw [hz]
    exact keyAt_time _ _ _ x
  have hwin : y d.C v e ∈ Set.Icc (log d.δ) (Schedule.h d.C - 2*d.δ^2) :=
    htime ▸ (show d.timeAt (d.speedIndex w) z i ∈ _ from hy)
  have hb : e ∈ E d.C v := (memE ..).mpr
    ⟨⟨(mem_filter.mp hi).2,mem_Icc.mp hl⟩,hwin.2.trans (sub_le_self _ (by positivity))⟩
  have he : z = d.stamp (d.speedIndex w) v e := by
    simp [hz,v,e,stamp,keyAt]
  have hfro : beforeKey d.C (d.B w) v e = a.baseRow w v i z := by
    rw [he]
    exact a.frozen_row hf hb (d.stamp_running hw hb hwin) (d.B w).z (d.q w.1)
  have hp : beforeKey d.C (d.B w) v e i = (l:ℝ)*d.C.τ - d.C.τ :=
    beforeKey_self (d.B w) hb hf.1 hf.2 d.sizes.toRegular
  have hrow : beforeKey d.C (d.B w) v e = a.lineRow w x i z (l-1) := by
    funext p
    rw [lineRow]
    by_cases hpi : p = i
    · subst p
      rw [update_self,hp,Nat.cast_sub (by have := (mem_Icc.mp hl).1; omega),Nat.cast_one]
      ring
    rw [update_of_ne hpi, hfro]
    simp only [baseRow, LevelWeights.Params.row, Maps.row, v, update_of_ne hpi]
  exact hrow

theorem Scale.line_step_eq (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hi : i ∈ d.sites) (hl : l ∈ Icc 2 d.C.L) (u : ℕ)
    (hz : z = d.keyAt (d.speedIndex w) (i,l) u)
    (hy : d.windowAt w i z) :
    priceStep d.C (d.B w) (update x i u) P (i,l) i = a.lineStep P w x i z l := by
  let e : Keys.Label d.g.m := (i,l)
  let v := update x i u
  have hrow : beforeKey d.C (d.B w) v e = a.lineRow w x i z (l-1) :=
    a.line_row_eq hf hw hi hl u hz hy
  have hp : beforeKey d.C (d.B w) v e i = (l:ℝ)*d.C.τ - d.C.τ := by
    rw [hrow,lineRow,update_self,Nat.cast_sub (by have := (mem_Icc.mp hl).1; omega),Nat.cast_one]
    ring
  have hnext : beforeKey d.C (d.B w) v e + bump i d.C.τ = a.lineRow w x i z l := by
    funext p
    by_cases hpi : p = i
    · subst p
      simp [lineRow, Pi.add_apply, bump,hp]
    rw [hrow]
    simp [lineRow, Pi.add_apply, bump,hpi]
  change P (beforeKey d.C (d.B w) v e + bump i d.C.τ) i -
    P (beforeKey d.C (d.B w) v e) i = _
  rw [hnext,hrow]
  rfl

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.keep_refresh
#print axioms Traffic.V2.Dyadic.Data.Scale.line_step_eq
