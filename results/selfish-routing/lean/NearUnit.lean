import NearSide
import NearCut
import KeyFee
import NearTime
import PairRestore

/-! An event can be charged only on its screened row. At the
emitting site, the donor level already passed. This puts the
pre-step level in the part where the response equals one. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw Margins
variable {d : Data} {a : Scale d} {Y : Prices d.g.m} {K J B l u q : ℕ} {r A : ℝ}
  {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {b : Keys.Label d.g.m} {z : ℤ}

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

theorem Scale.Near.kept_unit (H : a.Near K J r A) (he : b ∈ E d.C x)
    (hk : 0 < keep d.C (d.B w) x b) (hz : z = d.stamp (V) x b)
    (hr : d.runningFrom r (N) (V) (block d.C.D (N) b.1) z) :
    a.params.r ((a.frozen (N) (V) b.1 z).row x b.1) = 1 := by
  have hi : d.inBlock (N) (block d.C.D (N) b.1) b.1 :=
    ⟨((memE ..).mp he).1.1,rfl⟩
  have ht : log d.δ ≤ d.timeAt (V) z b.1 := by
    rw [hz,timeAt,stamp_eq,keyTime,add_sub_cancel_right]
    exact (kept_info hk).2.1.1
  have hs : d.C.X (x b.1) ≤ d.δ/4 := (Ramp.χ_support d.hd
    (lt_of_lt_of_eq (kept_info hk).2.2 (congrFun H.cutoff _))).2.le
  apply Response.R_one a.params.hc a.params.hU
  · have hd : d.donor ≤ (a.frozen (N) (V) b.1 z).row x b.1 := by
      rw [Maps.row,Scale.frozen,a.atKey_eq _ hi]
      exact d.donor_clock a _ ht hs
    have hm := d.donor_band.1.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) d.sizes.ht.le)
    change a.c+a.ξ ≤ _ * d.C.τ
    linarith only [hm,H.floor,H.small,d.hd,a.xc,a.hx]
  exact a.half_from (winTies b.1) hr hi (H.outer_off hk _)

theorem fits.same_block {n : ℕ} (h : d.fits n B) (hl : l < n) (hu : u < n) :
    d.inBlock n (block d.C.D n (d.atSlot n B l)) (d.atSlot n B u) :=
  ⟨(h.read hu).1.1,(h.read hu).1.2.trans (h.read hl).1.2.symm⟩


end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Near.kept_unit
