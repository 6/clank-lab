import ReverseAt
import PinMass

/-! The reverse price is paid at every atom in the pin band.
Here all atoms pass, even if the original offset did not. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
noncomputable section
variable {d : Data} {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ}
    {a b : Keys.Label d.g.m} {r : ℝ} {Y : Prices d.g.m}

theorem ReverseAt.pays (h : d.ReverseAt w x a b r)
    (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hh : d.screen.high = d.hot) (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hc : 1 - log r < d.clip * d.C.ν)
    (hκ : 1/d.δ^2 ≤ d.κ) (hz : d.clearAt x (d.speedIndex w) b a)
    {u : ℕ} (hu : u ∈ d.pinSet w x a b) :
    u ∈ d.P.S ∧ PinMass.c d.δ r * d.C.ν ≤ d.P.μ u ∧
    d.C.τ * d.back Y w x a b ≤ d.receipt Y w (update x b.1 u) (a,b) := by
  obtain ⟨hb,hlo,hhi,hx,hy,hn,he⟩ := h.atoms hr hr1 hm hc hu
  have hs : u ∈ d.P.S := mem_range.mpr (by omega : u < 2*d.clip+1)
  have hν : d.C.ν ≤ 1 := d.sizes.mesh.trans (by change d.δ^2 ≤ 1; nlinarith [d.hd,d.hs])
  refine ⟨hs,?_,?_⟩
  · rw [mul_comm]
    exact PinMass.mass_lower d.hd d.hκ d.sizes.hν hκ hν hlo hhi hx hy
  have hg : d.good (update x b.1 u) := by
    obtain ⟨v,hv⟩ := h.count
    have h' := d.good_update (i := b.1) (u := u) hv (by rw [hh]; exact fun hu => (hn hu).elim)
    rwa [update_idem] at h'
  have hcr := d.reverse_cross x (d.speedIndex w) a b h.order u _ hz h.anchor he h.same hb
  have hp := (d.prices_at Y w _ a b ht hf hw hg hcr).2
  rwa [back_update _ _ _ _ _ _ h.order] at hp

theorem ReverseAt.avg (h : d.ReverseAt w x a b r)
    (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hh : d.screen.high = d.hot) (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hc : 1 - log r < d.clip * d.C.ν)
    (hκ : 1/d.δ^2 ≤ d.κ) (hz : d.clearAt x (d.speedIndex w) b a)
    {f : ℕ → ℝ} (hlim : ∀ i, f i ≤ (3*d.C.τ/r)*d.back Y w x a b) :
    d.P.avg f * (((a.1.val - b.1.val : ℕ):ℝ)*d.C.ν) ≤
      3 / (PinMass.c d.δ r * r) * d.P.avg (fun u => d.receipt Y w (update x b.1 u) (a,b)) := by
  have ha := PinMass.c_pos d.hd r
  have hν := d.sizes.hν
  have pay := @ReverseAt.pays d w x a b r Y h ht hf hw hh hr hr1 hm hc hκ hz
  have hmean := (d.P.mono (fun i _ => hlim i)).trans (d.P.const _).le
  have hs : d.pinSet w x a b ⊆ d.P.S := fun _ hi => (pay hi).1
  have hsum := d.P.piece_le (f := fun u => d.receipt Y w (update x b.1 u) (a,b)) hs
    (fun i => d.receipt_nonneg Y w _ _ ht hf hw)
  refine (mul_le_mul_of_nonneg_right hmean (by positivity :
    0 ≤ ((a.1.val - b.1.val : ℕ):ℝ)*d.C.ν)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3/(PinMass.c d.δ r*r))))
  exact reverse_charge_of_card (d.pin_card w x a b) ha hr d.sizes.ht hν
    (le_max_right _ _) le_rfl (fun _ hi => (pay hi).2.1) (fun _ hi => (pay hi).2.2)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.ReverseAt.pays
#print axioms Traffic.V2.Dyadic.Data.ReverseAt.avg
