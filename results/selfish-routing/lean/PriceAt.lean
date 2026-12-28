import EventRows
import BeforeBand
import Interference

/-! The gain of a crossing controls both price changes. Each
price uses a fixed height at the site whose offset will vary. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw Function SwapScore Curl
noncomputable section
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample)
    (x : Fin d.g.m → ℕ) (a b : Keys.Label d.g.m)

def fwd : ℝ :=
  max (delta b.1 d.C.τ (fun p => Y.price p a.1) (pinRow d.C (d.B w) x b a)) 0

def back : ℝ :=
  max (-delta a.1 d.C.τ (fun p => Y.price p b.1) (pinRow d.C (d.B w) x a b)) 0

theorem fwd_update (hi : b.1 < a.1) (u : ℕ) :
    d.fwd Y w (update x a.1 u) a b = d.fwd Y w x a b := by
  unfold fwd
  rw [pinRow_update _ hi.ne']

theorem back_update (hi : b.1 < a.1) (u : ℕ) :
    d.back Y w (update x b.1 u) a b = d.back Y w x a b := by
  unfold back
  rw [pinRow_update _ hi.ne]

theorem prices_at (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hx : d.good x) (h : Crossing d.C x (k d.N w.1) (d.speedIndex w) a b) :
    d.C.τ * d.fwd Y w x a b ≤ d.receipt Y w x (a,b) ∧
    d.C.τ * d.back Y w x a b ≤ d.receipt Y w x (a,b) := by
  have hn := d.receipt_nonneg Y w x (a,b) ht hf hw
  obtain ⟨hp,hq⟩ := h.prices (z d.T.Z w.2.2) (d.q w.1) ht d.sizes.toRegular hf
    (d.prefix_mem w hw)
  unfold fwd back
  rw [mul_max_of_nonneg _ _ d.sizes.ht.le, mul_max_of_nonneg _ _ d.sizes.ht.le, mul_zero]
  refine ⟨max_le ?_ hn, max_le ?_ hn⟩ <;> unfold receipt <;> split
  · exact hp
  · rename_i he; exact (he ⟨hx,h⟩).elim
  · exact hq
  · rename_i he; exact (he ⟨hx,h⟩).elim

theorem fwd_actual (hf : fineClock d.C) (ha : 2 ≤ a.2) (haL : a.2 < d.C.L)
    (hb : b ∈ E d.C x) (hi : b.1 < a.1)
    (hs : Margins.block d.C.D (k d.N w.1) a.1 = Margins.block d.C.D (k d.N w.1) b.1)
    (hband : keyTime d.C x (d.speedIndex w) a < keyTime d.C x (d.speedIndex w) b ∧
      keyTime d.C x (d.speedIndex w) b ≤ keyTime d.C x (d.speedIndex w) (a.1,a.2+1)) :
    d.fwd Y w x a b =
      max (delta b.1 d.C.τ (fun p => Y.price p a.1) (beforeKey d.C (d.B w) x b)) 0 := by
  have he : beforeKey d.C (d.B w) x b a.1 = a.2 * d.C.τ :=
    (beforeKey_band_iff (j := d.speedIndex w) d.sizes.toRegular hf ha haL hb hi hs
      (((memE ..).mp hb).1.1.trans hi.le) (z d.T.Z w.2.2) (d.q w.1)).mpr hband
  unfold fwd pinRow
  rw [← he, update_eq_self]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fwd_update
#print axioms Traffic.V2.Dyadic.Data.back_update
#print axioms Traffic.V2.Dyadic.Data.prices_at
#print axioms Traffic.V2.Dyadic.Data.fwd_actual
