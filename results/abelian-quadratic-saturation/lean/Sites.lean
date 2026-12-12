import Saturation
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Interval

open Finset
open scoped BigOperators

namespace Saturation

abbrev Circle (P : Nat) := Fin P → Bool

def ModPeriodic (v : Word) (P : Nat) : Prop := ∀ t, v t = v (t % P)

def slot (h t : Nat) (c : Fin 1024) : Prop :=
  t % (2048*h) = (2*(c : Nat)+1)*h

instance (h t : Nat) (c : Fin 1024) : Decidable (slot h t c) :=
  inferInstanceAs (Decidable (_ = _))

theorem slot_unique {h t : Nat} (hh : 0 < h) {c c' : Fin 1024}
    (hc : slot h t c) (hc' : slot h t c') : c = c' := by
  unfold slot at hc hc'
  have he := Nat.eq_of_mul_eq_mul_right hh (hc.symm.trans hc')
  exact Fin.ext (by omega)

theorem slot_odd {h t : Nat} (hc : slot h t c) : t % (2*h) = h % (2*h) := by
  have hd : 2*h ∣ 2048*h := ⟨1024, by ring⟩
  rw [← Nat.mod_mod_of_dvd t hd]
  unfold slot at hc
  rw [hc]
  have he : (2*(c : Nat)+1)*h = h + (c : Nat)*(2*h) := by ring
  rw [he, Nat.add_mul_mod_self_right]

theorem slot_dvd {h t : Nat} (hc : slot h t c) : h ∣ t := by
  unfold slot at hc
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [← Nat.mod_mod_of_dvd t (show h ∣ 2048*h from dvd_mul_left _ _), hc]
  exact Nat.mul_mod_left _ _

noncomputable def siteColor (h t : Nat) : Option (Fin 1024) := by
  classical
  exact if e : ∃ c, slot h t c then some (Classical.choose e) else none

theorem siteColor_some {h t : Nat} (hh : 0 < h) {c : Fin 1024} :
    siteColor h t = some c ↔ slot h t c := by
  classical
  unfold siteColor
  split
  · rename_i hc
    have hh' := Classical.choose_spec hc
    constructor
    · intro h
      exact Option.some.inj h ▸ hh'
    · intro he
      exact congrArg some (slot_unique hh hh' he)
  · rename_i hn
    exact ⟨fun h => by contradiction, fun hc => (hn ⟨c,hc⟩).elim⟩

def residue (P : Nat) (hp : 0 < P) (t : Nat) : Fin P :=
  ⟨t % P, Nat.mod_lt t hp⟩

theorem residue_inj_on_span (hp : 0 < P) {a L x y : Nat}
    (hL : L ≤ P) (hx : x < L) (hy : y < L)
    (he : residue P hp (a+x) = residue P hp (a+y)) : x = y := by
  have eqmod : (a+x) % P = (a+y) % P := congrArg Fin.val he
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx he.symm eqmod.symm (by omega)).symm
  have hx' := Nat.mod_add_div (a+x) P
  have hy' := Nat.mod_add_div (a+y) P
  have hq : (a+x)/P ≤ (a+y)/P := Nat.div_le_div_right (by omega)
  by_cases e : (a+x)/P = (a+y)/P
  · rw [e, eqmod] at hx'
    omega
  have hlt : (a+x)/P + 1 ≤ (a+y)/P := by omega
  have hh := Nat.mul_le_mul_left P hlt
  rw [Nat.mul_add, Nat.mul_one] at hh
  rw [eqmod] at hx'
  omega

noncomputable def assignment (old : Word) (h P : Nat) (hp : 0 < P) (f : Circle P) : Word :=
  fun t => if h ∣ t then
    match siteColor h t with
    | some c => if f (residue P hp t) then c.succ else 0
    | none => 0
  else old t

theorem assignment_unchanged (hn : ¬h ∣ t) :
    assignment old h P hp f t = old t := by
  simp [assignment, hn]

theorem assignment_at_slot (hh : 0 < h) (hc : slot h t c) :
    assignment old h P hp f t = (if f (residue P hp t) then c.succ else 0) := by
  simp [assignment, slot_dvd hc, (siteColor_some hh).2 hc]

theorem assignment_reserved (hh : 0 < h) (hdiv : 2*h ∣ H) (ht : H ∣ t) :
    assignment old h P hp f t = 0 := by
  have htwo := hdiv.trans ht
  have hone : h ∣ t := (show h ∣ 2*h from dvd_mul_left _ _).trans htwo
  have hn : ¬∃ c, slot h t c := by
    rintro ⟨c,hc⟩
    have he := slot_odd hc
    rw [Nat.mod_eq_zero_of_dvd htwo, Nat.mod_eq_of_lt (by omega : h < 2*h)] at he
    omega
  simp [assignment, hone, siteColor, hn]

theorem assignment_periodic (hold : ModPeriodic old Q) (hQP : Q ∣ P)
    (hdiv : 2048*h ∣ P) : ModPeriodic (assignment old h P hp f) P := by
  intro t
  have he : t % P % (2048*h) = t % (2048*h) := Nat.mod_mod_of_dvd _ hdiv
  have hd : h ∣ P := (show h ∣ 2048*h from dvd_mul_left _ _).trans hdiv
  have hh : h ∣ t ↔ h ∣ t % P := by
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hd]
  have hs : siteColor h t = siteColor h (t % P) := by
    have hpos : 0 < h := by
      by_contra! hn
      have hz : h = 0 := by omega
      subst h
      simp at hdiv
      omega
    have hslot (c : Fin 1024) : slot h t c ↔ slot h (t%P) c := by
      simp [slot, he]
    cases hcolor : siteColor h t with
    | some c => exact ((siteColor_some hpos).2 ((hslot c).1 ((siteColor_some hpos).1 hcolor))).symm
    | none =>
      cases hcolor' : siteColor h (t%P) with
      | none => rfl
      | some c =>
        have hsome := (siteColor_some hpos).2 ((hslot c).2 ((siteColor_some hpos).1 hcolor'))
        simp [hcolor] at hsome
  have hr : residue P hp (t % P) = residue P hp t := by
    apply Fin.ext
    exact Nat.mod_mod _ _
  have ho : old t = old (t % P) := by
    rw [hold t, hold (t%P), Nat.mod_mod_of_dvd _ hQP]
  simp only [assignment, ← hh, ← hs, hr, ← ho]

theorem inventory_sum (w : Word) (a d : Nat) (c : Alphabet) :
    inventory w a d c = ∑ i : Fin d, if w (a+(i : Nat)) = c then 1 else 0 := by
  induction d with
  | zero => simp [inventory]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    have hm := prefix_mono w c a d
    unfold inventory
    rw [show a+(d+1) = (a+d)+1 by omega, prefixCount]
    split <;> omega

theorem inventory_periodic (hv : ModPeriodic v P) (a d : Nat) :
    inventory v a d = inventory v (a % P) d := by
  funext c
  rw [inventory_sum, inventory_sum]
  apply sum_congr rfl
  intro i _
  rw [hv (a+i), hv (a%P+i), Nat.mod_add_mod]

def Sites (h a d : Nat) (c : Fin 1024) := {i : Fin d // slot h (a+i) c}

instance (h a d : Nat) (c : Fin 1024) : Fintype (Sites h a d c) := by
  unfold Sites
  infer_instance

instance (h a d : Nat) (c : Fin 1024) : DecidableEq (Sites h a d c) := by
  unfold Sites
  infer_instance

theorem periodic_site_card (a d L r : Nat) (hL : 0 < L) (hr : r < L) :
    d/L ≤ Fintype.card {i : Fin d // (a+i) % L = r} := by
  let x := (r + L - a%L) % L
  have hx : x < L := Nat.mod_lt _ hL
  have hq : (a+x) % L = r := by
    have ha := Nat.mod_lt a hL
    have he : a%L + (r+L-a%L) = r+L := by omega
    rw [← Nat.mod_add_mod, show x = (r+L-a%L)%L from rfl, Nat.add_mod_mod, he]
    simp [Nat.mod_eq_of_lt hr]
  let f (i : Fin (d/L)) : {i : Fin d // (a+i) % L = r} :=
    ⟨⟨i*L+x, by
      have hi := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hi
      have hd := Nat.div_mul_le_self d L
      omega⟩, by
      change (a + (i*L+x)) % L = r
      rw [show a + (i*L+x) = (a+x)+i*L by omega, Nat.add_mul_mod_self_right, hq]⟩
  rw [← Fintype.card_fin (d/L)]
  apply Fintype.card_le_of_injective f
  intro i j he
  have hh := congrArg (fun y : {i : Fin d // (a+i) % L = r} => (y.1 : Nat)) he
  change (i : Nat)*L+x = (j : Nat)*L+x at hh
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hL (Nat.add_right_cancel hh))

theorem site_card_lower (hh : 0 < h) :
    d/(2048*h) ≤ Fintype.card (Sites h a d c) := by
  apply periodic_site_card
  · positivity
  · apply Nat.mul_lt_mul_of_pos_right _ hh
    have hc := c.isLt
    omega

theorem multiples_card_upper (a d H : Nat) (hH : 0 < H) :
    Fintype.card {i : Fin d // H ∣ a+i} ≤ d/H+1 := by
  let f (i : {i : Fin d // H ∣ a+i}) : Fin (d/H+1) :=
    ⟨(i.1 : Nat)/H, Nat.lt_succ_of_le (Nat.div_le_div_right i.1.isLt.le)⟩
  rw [← Fintype.card_fin (d/H+1)]
  apply Fintype.card_le_of_injective f
  intro i j he
  have hq : (i.1 : Nat)/H = (j.1 : Nat)/H := congrArg Fin.val he
  have hmod (k : {i : Fin d // H ∣ a+i}) : (a+((k.1 : Nat)%H))%H = 0 := by
    rw [Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd k.2]
  have hrem := residue_inj_on_span (a := a) (L := H) hH le_rfl
    (Nat.mod_lt (i.1 : Nat) hH) (Nat.mod_lt (j.1 : Nat) hH)
    (by apply Fin.ext; exact (hmod i).trans (hmod j).symm)
  have hi := Nat.mod_add_div (i.1 : Nat) H
  have hj := Nat.mod_add_div (j.1 : Nat) H
  rw [hrem, hq] at hi
  exact Subtype.ext (Fin.ext (hi.symm.trans hj))

theorem compare_inventory (v w : Word) (a d H : Nat) (hH : 0 < H)
    (hzero : ∀ t, H ∣ t → v t = 0)
    (hagree : ∀ t, ¬H ∣ t → w t = v t) (c : Fin 1024) :
    inventory v a d c.succ ≤ inventory w a d c.succ ∧
      inventory w a d c.succ ≤ inventory v a d c.succ + (d/H+1) := by
  rw [inventory_sum, inventory_sum]
  set I : Word → Fin d → Nat := fun u i => if u (a+(i : Nat)) = c.succ then 1 else 0
  change (∑ i, I v i) ≤ (∑ i, I w i) ∧
    (∑ i, I w i) ≤ (∑ i, I v i) + (d/H+1)
  have hc : (0 : Alphabet) ≠ c.succ := Fin.ne_of_val_ne (by simp)
  constructor
  · apply sum_le_sum
    intro i _
    by_cases h : H ∣ a+(i : Nat)
    · simp [I, hzero _ h, hc]
    · simp [I, hagree _ h]
  · calc
      _ ≤ ∑ i : Fin d, (I v i + if H ∣ a+(i : Nat) then 1 else 0) := by
        apply sum_le_sum
        intro i _
        by_cases h : H ∣ a+(i : Nat)
        · simp [I, hzero _ h, hc, h]
          split <;> omega
        · simp [I, hagree _ h, h]
      _ ≤ _ := by
        rw [sum_add_distrib]
        apply Nat.add_le_add_left
        rw [sum_boole]
        rw [← Fintype.card_of_subtype (p := fun i : Fin d => H ∣ a+(i : Nat)) _ (by simp)]
        exact multiples_card_upper a d H hH

end Saturation
