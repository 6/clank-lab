import ReplayCell
import DonorLevel
import PairScreen

/-! The selected sites and the untouched anchors are on the flat
part of the response. This holds in the full running window. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule Finset
variable {d : Data} (a : Scale d) {K B j l u : ℕ} {z : ℤ} {i : Fin d.g.m}
  {r T : ℝ}

theorem Interior.unit (h : d.Interior r T l) (hc : 2*a.c ≤ r) (hU : 16 ≤ a.params.U) :
    a.params.r l = 1 ∧ a.params.b l = a.params.p l := by
  have hb : r ≤ a.params.p l := h.floor
  have hr : a.params.p l ≤ 1 := h.one
  have hx := a.params.hx
  change 2*a.params.c ≤ r at hc
  exact ⟨Response.R_one a.params.hc a.params.hU (by linarith [a.params.xc]) (by linarith),
    Response.θ_eq hx a.params.hU (by linarith [a.params.xc]) (by linarith)⟩

theorem Scale.anchor_unit (hc : 2*a.c ≤ r) (hr : 8*r ≤ d.δ) (hU : 16 ≤ a.params.U)
    (ht : d.running K j B z) (hi : d.inBlock K B i)
    (ties : Fin d.g.m → Bool) (hu : d.central u) :
    a.params.r ((a.atKey K j B z ties).level i u) = 1 := by
  rw [a.atKey_eq ties hi]
  let t := d.timeAt j z i
  let v := a.params.clockLevel (ties i) t (d.C.X u)
  obtain ⟨hl,hh⟩ := ht i hi
  have hd : d.donor ≤ v := by
    unfold v
    rw [a.params.le_clockLevel_iff _ _ _ d.donor_band.2.1 d.donor_band.2.2]
    have hp := (d.donor_margin hu.2).trans_le hl
    split
    · exact hp.le
    · exact hp
  have h2 := d.donor_band.2.1.trans hd
  have hL : v ≤ d.C.L := (a.params.clockLevel_range ..).2
  have hfl : r ≤ v*d.C.τ := le_trans (by linarith only [hr,d.hd] : r ≤ d.δ/5)
    (d.donor_band.1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) d.sizes.ht.le))
  have hlow : -d.δ/4+d.δ^3 ≤ 0 := by
    have hs : d.δ^2 ≤ 1/4 := by nlinarith [d.hd,d.hs]
    nlinarith only [mul_le_mul_of_nonneg_right hs d.hd.le]
  have hcell : d.Interior r t v := by
    refine ⟨h2,hL,hh,hfl,le_trans (hlow.trans hu.1) ?_⟩
    rw [Ramp.X,le_sub_iff_add_le]
    have hy := (a.params.le_clockLevel_iff (ties i) t (d.C.X u) h2 hL).mp (le_refl v)
    split at hy
    · exact hy
    · exact hy.le
  exact (hcell.unit a hc hU).1

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Interior.unit
#print axioms Traffic.V2.Dyadic.Data.Scale.anchor_unit
