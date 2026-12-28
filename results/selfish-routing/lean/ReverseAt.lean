import ForwardAt
import PinWindow

/-! A pin replaces the earlier site. The frozen sample only
needs to allow one passing offset at this site. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
noncomputable section
variable (d : Data) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (a b : Keys.Label d.g.m)

structure ReverseAt (r : ℝ) : Prop where
  order : b.1 < a.1
  same : Margins.block d.C.D (k d.N w.1) a.1 = Margins.block d.C.D (k d.N w.1) b.1
  far : d.η * k d.N w.1 ≤ ((a.1.val - b.1.val : ℕ):ℝ)
  anchor : a ∈ E d.C x
  single : d.C.D ≤ b.1.val
  lower : 2 ≤ b.2
  upper : b.2 ≤ d.C.L
  pin : r ≤ b.2*d.C.τ
  cap : b.2*d.C.τ ≤ 3*r/2
  count : ∃ v, d.passes x b.1 v
  inside : d.interiorExcept b a x
  start : log (2*r) ≤ keyTime d.C x (d.speedIndex w) a - (d.speedIndex w*d.C.ν)*b.1.val
  stop : keyTime d.C x (d.speedIndex w) a - (d.speedIndex w*d.C.ν)*b.1.val ≤ Schedule.h d.C - d.δ^2

variable {d w x a b} {r : ℝ}

theorem ReverseAt.erase {u : ℕ} (h : d.ReverseAt w (update x b.1 u) a b r) :
    d.ReverseAt w x a b r := by
  have ht : keyTime d.C (update x b.1 u) (d.speedIndex w) a =
      keyTime d.C x (d.speedIndex w) a := by
    rw [keyTime,y,update_of_ne h.order.ne']
    rfl
  refine ⟨h.order,h.same,h.far,(d.stays x a b.1 h.order.ne' u).mp h.anchor,
    h.single,h.lower,h.upper,h.pin,h.cap,?_,(d.interior_update b a u).mp h.inside,?_,?_⟩
  · simpa only [passes,update_idem] using h.count
  · rw [← ht]; exact h.start
  · rw [← ht]; exact h.stop

def pinSet (d : Data) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (a b : Keys.Label d.g.m) :=
  let q := d.tie x (d.speedIndex w) b a
  Ioc q.toNat (q.toNat + (a.1.val-b.1.val))

theorem pin_card (d : Data) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (a b : Keys.Label d.g.m) :
    (d.pinSet w x a b).card = a.1.val-b.1.val := by
  simp [pinSet]

theorem ReverseAt.atoms (h : d.ReverseAt w x a b r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hc : 1 - log r < d.clip * d.C.ν)
    {u : ℕ} (hu : u ∈ d.pinSet w x a b) :
    (u:ℤ) ∈ Ioc (d.tie x (d.speedIndex w) b a)
      (d.tie x (d.speedIndex w) b a + (a.1.val - b.1.val : ℕ)) ∧
    0 < u ∧ u < 2*d.clip ∧ 0 ≤ d.C.X u ∧ d.C.X u ≤ 1 - log r ∧ ¬d.hot u ∧
    b ∈ E d.C (update x b.1 u) := by
  have hi := d.pin_interior x (d.speedIndex w) a b h.order hr hr1 h.pin h.cap
    h.start h.stop hm d.sizes.mesh hc
  have ho := h.order
  have hq := (hi (d.tie x (d.speedIndex w) b a + 1) (mem_Ioc.mpr ⟨by omega,by omega⟩)).1
  unfold pinSet at hu
  obtain ⟨hl,hr'⟩ := mem_Ioc.mp hu
  have hb : (u:ℤ) ∈ Ioc (d.tie x (d.speedIndex w) b a)
      (d.tie x (d.speedIndex w) b a + (a.1.val - b.1.val : ℕ)) :=
    mem_Ioc.mpr ⟨by omega,by omega⟩
  obtain ⟨h₁,h₂⟩ := hi u hb
  exact ⟨hb,by omega,by omega,d.pin_window x (d.speedIndex w) a b ho h.single h.lower
    h.upper hr h.pin h.cap h.start h.stop hm d.sizes.mesh u hb⟩

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.ReverseAt.erase
#print axioms Traffic.V2.Dyadic.Data.pin_card
#print axioms Traffic.V2.Dyadic.Data.ReverseAt.atoms
