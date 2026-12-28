import EntryTotal
import EntryMass
import Later

/-! One upper bound per pinned coordinate and level, valid simultaneously
over the whole interval. Split the drops at the same distance as for Later. -/
namespace Traffic.V2.Dyadic.Data
open Finset Function Schedule DyadLaw Real ExRoads
open scoped Classical
noncomputable section

variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)
    (i : Fin d.g.m) (r : ℝ) (l : ℕ)

/-- Only these sites are ever pinned at a retained event. This
keeps the margin on the left and the screen on the other sites. -/
def usedPin := ∃ e : Keys.Label d.g.m, pred e.1 = i ∧ 0 < keep d.C (d.B w) x e

def pinPeak :=
  d.pinSite Y w r i x l + if d.outsideGood x i then
    ∑ e ∈ E d.C x, if d.usedPin w x i ∨ d.η * k d.N w.1 ≤ ((e.1.val - i.val : ℕ) : ℝ)
      then d.dropAt Y w x i l r e else 0
    else 0

theorem pinPeak_nn : 0 ≤ d.pinPeak Y w x i r l := by
  refine add_nonneg ?_ ?_
  · unfold pinSite
    split
    · exact le_max_right ..
    · exact le_rfl
  · split
    · apply sum_nonneg
      intro e _
      split
      · exact d.drop_nn ..
      · exact le_rfl
    · exact le_rfl

variable {Y w x i r l}

theorem pinPeak_bound (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3) (hl : l ∈ PinMass.levels r d.C.τ)
    (hg : d.outsideGood x i) (hu : d.usedPin w x i) {e : Keys.Label d.g.m}
    (he : e ∈ E d.C x) (ha : d.during w x i e r) :
    max (-Y.price (pinRow d.C (d.B w) x e (i,l)) i) 0 ≤ d.pinPeak Y w x i r l := by
  obtain ⟨hl₁,hl₂⟩ := d.pin_range hτ hr hl
  have hm := d.sizes.grid l (by omega) hl₂
  have hrow : d.g.has (d.entry w r x) :=
    common_has _ _ d.sizes.toRegular (d.prefix_mem w hw)
  rw [pinPeak, pinSite, ite_eq_left ⟨ha.1,hg⟩, ite_eq_left hg]
  simp only [hu, true_or, ↓reduceIte]
  exact d.pinned_bound ht hw hm (fixed_has hrow i hm)
    (fun j hj => update_of_ne hj _ _) (update_self ..) he ha

variable (Y w x) (hτ : d.C.τ ≤ r/6)

def pinClose (i : Fin d.g.m) (e : Keys.Label d.g.m) :=
  d.usedPin w x i ∧ d.during w x i e r ∧ i < e.1 ∧
    ((e.1.val - i.val : ℕ) : ℝ) < d.η * k d.N w.1

def pinNear :=
  ∑ i, if d.outsideGood x i then
    (PinMass.natLaw d.sizes.ht hτ).avg fun l => ∑ e ∈ E d.C x,
      if d.pinClose w x (r := r) i e then d.back Y w x e (i,l) else 0
  else 0

def pinTotal :=
  ∑ i, (PinMass.natLaw d.sizes.ht hτ).avg (d.pinPeak Y w x i r)

theorem pin_split :
    d.pinTotal Y w x hτ = d.pinnedStart Y w hτ x + d.pinFar w x Y hτ + d.pinNear Y w x hτ := by
  rw [pinTotal, pinnedStart, pinFar, pinNear, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : d.outsideGood x i
  · rw [ite_eq_left h, ite_eq_left h, add_assoc, ← Law.add, ← Law.add]
    apply congrArg (Law.avg _)
    funext l
    rw [pinPeak, ite_eq_left h, ← sum_add_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
    rcases le_or_gt (d.η * k d.N w.1) ((e.1.val - i.val : ℕ) : ℝ) with h'|h'
    · simp [dropAt, pinOpen, pinClose, h', not_lt.mpr h']
    · by_cases hu : d.usedPin w x i <;> simp [dropAt, pinOpen, pinClose, h', not_le.mpr h', hu]
  · unfold pinPeak
    simp [h]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.pinPeak_nn
#print axioms Traffic.V2.Dyadic.Data.pinPeak_bound
#print axioms Traffic.V2.Dyadic.Data.pin_split
