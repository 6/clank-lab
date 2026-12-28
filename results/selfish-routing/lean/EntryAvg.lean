import PinEntry
import CommonRow

/-! Payment at the common entry time. The pin is sampled independently.
We can pay by restoring a fresh offset at that site, since one offset
in the band can support only one pin. -/
namespace Traffic.V2
open Finset Function
open scoped Classical
noncomputable section

theorem Law.refresh_price {α β ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Law α) (Q : Law β) (i : ι) (hit : α → β → Prop)
    {K : ℝ} (hK : 0 ≤ K)
    (cap : ∀ b ∈ Q.S, Q.μ b ≤ K * ∑ u ∈ P.S, if hit u b then P.μ u else 0)
    (unique : ∀ u ∈ P.S, ∀ b ∈ Q.S, ∀ b' ∈ Q.S, hit u b → hit u b' → b = b')
    (F : (ι → α) → β → ℝ) (G : (ι → α) → ℝ)
    (hf : ∀ x b, 0 ≤ F x b) (hg : ∀ x, 0 ≤ G x)
    (pay : ∀ x, ∀ b ∈ Q.S, ∀ u ∈ P.S, hit u b → F x b ≤ G (update x i u)) :
    (P.iid ι).avg (fun x => Q.avg (F x)) ≤ K * (P.iid ι).avg G := by
  rw [P.refresh i G, ← Law.scale]
  refine Law.mono _ fun x _ => ?_
  have one (u : α) (hu : u ∈ P.S) :
      (∑ b ∈ Q.S, if hit u b then F x b else 0) ≤ G (update x i u) := by
    by_cases h : ∃ b ∈ Q.S, hit u b
    · obtain ⟨b,hb,he⟩ := h
      rw [sum_eq_single_of_mem b hb, ite_eq_left he]
      · exact pay x b hb u hu he
      · intro c hc hcb
        exact ite_eq_right fun h' => hcb (unique u hu c hc b hb h' he)
    · refine le_trans (le_of_eq (sum_eq_zero ?_)) (hg _)
      exact fun b hb => ite_eq_right fun he => h ⟨b,hb,he⟩
  calc
    _ ≤ ∑ b ∈ Q.S, (K * ∑ u ∈ P.S, if hit u b then P.μ u else 0) * F x b :=
      sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (cap b hb) (hf x b)
    _ = K * ∑ u ∈ P.S, P.μ u * ∑ b ∈ Q.S, if hit u b then F x b else 0 := by
      simp only [mul_assoc, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (one u hu) (P.prob u hu)) hK

#print axioms Traffic.V2.Law.refresh_price

namespace Dyadic.Data
open Schedule Real
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample) (r : ℝ)
    (i : Fin d.g.m) (x : Fin d.g.m → ℕ)

def entry := common d.C (d.B w) x (log (2*r))

def pinSite (l : ℕ) : ℝ :=
  if d.C.D ≤ i.val ∧ d.outsideGood x i then
    max (-Y.price (update (d.entry w r x) i (l*d.C.τ)) i) 0
  else 0

def entrySite : ℝ :=
  if d.C.D ≤ i.val ∧ d.good x ∧ r ≤ d.entry w r x i then
    max (-Y.price (d.entry w r x) i) 0
  else 0

def entryBand (u l : ℕ) :=
  d.C.X u + Band.roundedLog d.C.ν (l*d.C.τ) ≤ log (2*r) ∧
    log (2*r) < d.C.X u + Band.roundedLog d.C.ν (↑(l+1:ℕ)*d.C.τ)

variable {r i x} {l u : ℕ} {A : ℝ}

theorem r_clock (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3) : log (2*r) ≤ h d.C := by
  apply log_le_log
  · linarith [d.sizes.ht]
  · linarith [d.sizes.hs]

theorem band_entry (hf : fineClock d.C) (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3)
    (hi : d.C.D ≤ i.val) (hl : l ∈ PinMass.levels r d.C.τ) (hu : d.entryBand r u l) :
    d.entry w r (update x i u) i = l*d.C.τ := by
  have hL : l < d.C.L := by
    suffices (l : ℝ) < d.C.L by exact_mod_cast this
    apply lt_of_mul_lt_mul_right _ d.sizes.ht.le
    linarith [d.sizes.big, ((PinMass.mem_levels d.sizes.ht hτ).mp hl).2]
  refine (common_band_iff _ d.sizes.toRegular hf hi
    (d.pin_range hτ hr hl).1 hL (d.r_clock hτ hr)).2 ?_
  simpa only [y, update_self, entryBand] using hu

theorem entry_restore (hf : fineClock d.C) (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3)
    (hi : d.C.D ≤ i.val) (hl : l ∈ PinMass.levels r d.C.τ) (hu : d.entryBand r u l) :
    update (d.entry w r x) i (l*d.C.τ) = d.entry w r (update x i u) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [update_self, d.band_entry w hf hτ hr hi hl hu]
  · rw [update_of_ne hj]
    exact common_congr _ _ (update_of_ne hj u x).symm

theorem pin_entry_avg (hf : fineClock d.C) (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3)
    (hi : d.C.D ≤ i.val) (hh : d.screen.high = d.hot)
    (hA : 0 ≤ A)
    (cap : ∀ l ∈ PinMass.levels r d.C.τ, (PinMass.natLaw d.sizes.ht hτ).μ l ≤
      A * ∑ u ∈ d.P.S, if d.entryBand r u l then d.P.μ u else 0)
    (cool : ∀ l ∈ PinMass.levels r d.C.τ, ∀ u ∈ d.P.S, d.entryBand r u l → ¬d.hot u) :
    (d.P.iid _).avg (fun x => (PinMass.natLaw d.sizes.ht hτ).avg (d.pinSite Y w r i x)) ≤
      A * (d.P.iid _).avg (d.entrySite Y w r i) := by
  refine Law.refresh_price d.P _ i (d.entryBand r) hA cap ?_ _ _ ?_ ?_ ?_
  · intro u _ b hb c hc hu hv
    have e := (d.band_entry w (x := fun _ => u) hf hτ hr hi hb hu).symm.trans
      (d.band_entry w hf hτ hr hi hc hv)
    exact_mod_cast mul_right_cancel₀ d.sizes.ht.ne' e
  · intro x l
    unfold pinSite
    split
    · exact le_max_right ..
    · exact le_rfl
  · intro x
    unfold entrySite
    split
    · exact le_max_right ..
    · exact le_rfl
  · intro x l hl u hm he
    have el := d.band_entry w (x := x) hf hτ hr hi hl he
    have hr' := ((PinMass.mem_levels d.sizes.ht hτ).mp hl).1
    unfold pinSite entrySite
    split
    · rename_i h'
      obtain ⟨v,hv⟩ := h'.2.1
      have hgood : d.good (update x i u) := by
        have hu : ¬ d.screen.high u := by rw [hh]; exact cool l hl u hm he
        simpa only [update_idem] using
          d.good_update (x := update x i v) (i := i) hv (fun h => (hu h).elim)
      rw [ite_eq_left ⟨hi,hgood,el.symm ▸ hr'⟩, d.entry_restore w hf hτ hr hi hl he]
    · split
      · exact le_max_right ..
      · exact le_rfl

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Dyadic.Data.entry_restore
#print axioms Traffic.V2.Dyadic.Data.pin_entry_avg
