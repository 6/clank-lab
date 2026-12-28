import IntervalAvg
import PriceAt

/-! The forward comparison after fixing the anchor and the
other offsets. Only one witness of a positive charge is needed
to set the interval and to put the anchor in the event list. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
open scoped Classical
noncomputable section
variable (d : Data) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (a b : Keys.Label d.g.m)

/-- Conditions on the sample that was charged, before averaging. -/
structure ForwardAt (A : ℝ) : Prop where
  order : b.1 < a.1
  same : Margins.block d.C.D (k d.N w.1) a.1 = Margins.block d.C.D (k d.N w.1) b.1
  far : d.η * k d.N w.1 ≤ ((a.1.val - b.1.val : ℕ):ℝ)
  anchor : b ∈ E d.C x
  lower : 2 ≤ a.2
  upper : a.2 < d.C.L
  level : 2*d.C.τ ≤ a.2*d.C.τ*d.δ^2
  count : d.good x
  inside : d.interiorExcept a b x
  cap : |d.C.X (x a.1)| ≤ A
  time : keyTime d.C x (d.speedIndex w) a < keyTime d.C x (d.speedIndex w) b ∧
    keyTime d.C x (d.speedIndex w) b ≤ keyTime d.C x (d.speedIndex w) (a.1,a.2+1)

def passes (i : Fin d.g.m) (u : ℕ) := d.good (update x i u)

theorem passes_mono (i : Fin d.g.m) (hh : d.screen.high = d.hot) :
    Monotone (d.passes x i) := by
  intro u v huv
  change d.good (update x i u) → d.good (update x i v)
  intro hg
  simpa only [update_idem] using
    d.good_raise (i := i) (u := v) hg hh (by rwa [update_self])

theorem stays (i : Fin d.g.m) (hi : b.1 ≠ i) (u : ℕ) :
    b ∈ E d.C (update x i u) ↔ b ∈ E d.C x := by
  rw [memE,memE,y,y,update_of_ne hi]

variable {d w x a b} {A : ℝ} {u : ℕ} {Y : Prices d.g.m}

theorem ForwardAt.band (h : d.ForwardAt w (update x a.1 u) a b A) :
    (u:ℤ) ∈ Ico (d.tie x (d.speedIndex w) a b-d.width a.2) (d.tie x (d.speedIndex w) a b) :=
  (d.level_band x (d.speedIndex w) a b h.order.ne' u).mp h.time

theorem ForwardAt.pays (h : d.ForwardAt w (update x a.1 u) a b A)
    (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S)
    (hc : d.clearAt x (d.speedIndex w) a b)
    (v : ℕ) (hv : (v:ℤ) ∈ Ico (d.tie x (d.speedIndex w) a b - (a.1.val - b.1.val : ℕ))
      (d.tie x (d.speedIndex w) a b)) (hg : d.passes x a.1 v) :
    d.C.τ * d.fwd Y w x a b ≤ d.receipt Y w (update x a.1 v) (a,b) := by
  have hb := (d.stays x b a.1 h.order.ne u).mp h.anchor
  have hlarge := d.width_large hf (show 0 < a.2 from lt_of_lt_of_le (by decide) h.lower) h.upper
  have ht' := (d.level_band x (d.speedIndex w) a b h.order.ne' v).mpr
    (mem_Ico.mpr ⟨by have hl := (mem_Ico.mp hv).1; omega, (mem_Ico.mp hv).2⟩)
  have ha := d.forward_admitted _ _ ((d.stays x b a.1 h.order.ne v).mpr hb) h.order
    (mem_Icc.mpr ⟨h.lower,h.upper.le⟩) ht'.1
  have hcr := d.forward_cross x (d.speedIndex w) a b h.order v _ hc ha hb h.same hv
  have hp := (d.prices_at Y w _ a b ht hf hw hg hcr).1
  rwa [fwd_update _ _ _ _ _ _ h.order] at hp

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.passes_mono
#print axioms Traffic.V2.Dyadic.Data.stays
#print axioms Traffic.V2.Dyadic.Data.ForwardAt.band
#print axioms Traffic.V2.Dyadic.Data.ForwardAt.pays
