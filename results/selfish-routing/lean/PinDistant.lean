import Distant
import ReverseExpected

/-! The earlier site is pinned at an independent level.
Its original offset need not be within the truncation. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule DyadLaw Function
open scoped Classical
noncomputable section
variable (d : Data) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)
    (i : Fin d.g.m) (a : Keys.Label d.g.m) (r : ℝ)

def outsideGood : Prop :=
  (∃ v, d.passes x i v) ∧ ∀ j, j ≠ i → 0 < x j ∧ x j < 2*d.clip

def during : Prop :=
  d.C.D ≤ i.val ∧ Margins.block d.C.D (k d.N w.1) a.1 = Margins.block d.C.D (k d.N w.1) i ∧
    log (2*r) ≤ d.localTime x (d.speedIndex w) i a ∧ d.localTime x (d.speedIndex w) i a ≤ Schedule.h d.C - d.δ^2

def pinOpen : Prop :=
  d.during w x i a r ∧ i < a.1 ∧ d.η * k d.N w.1 ≤ ((a.1.val - i.val : ℕ) : ℝ)

variable {r} (Y : Prices d.g.m) (hτ : d.C.τ ≤ r/6)

def pinFar : ℝ :=
  ∑ j, if d.outsideGood x j then
    (PinMass.natLaw d.sizes.ht hτ).avg fun l => ∑ e ∈ E d.C x,
      if d.pinOpen w x j e r then d.back Y w x e (j,l) else 0
  else 0

def pinCost (p : d.Duo) : ℝ :=
  if d.outsideGood x p.2.1 ∧ p.2.2 ∈ PinMass.levels r d.C.τ ∧
      p.1 ∈ E d.C x ∧ d.pinOpen w x p.2.1 p.1 r then
    (PinMass.natLaw d.sizes.ht hτ).μ p.2.2 * d.back Y w x p.1 p.2
  else 0

include hτ in
theorem pin_range (hr' : r ≤ 1/3) {l : ℕ} (hl : l ∈ PinMass.levels r d.C.τ) :
    2 ≤ l ∧ l ≤ d.C.L := by
  have ht := d.sizes.ht
  obtain ⟨h₁,h₂⟩ := (PinMass.mem_levels ht hτ).mp hl
  constructor
  · suffices (2:ℝ) ≤ l by exact_mod_cast this
    apply le_of_mul_le_mul_right _ ht
    linarith
  · suffices (l:ℝ) ≤ d.C.L by exact_mod_cast this
    apply le_of_mul_le_mul_right _ ht
    linarith [d.sizes.big]

theorem pinCost_nn (p : d.Duo) : 0 ≤ d.pinCost w x Y hτ p := by
  unfold pinCost
  split
  · rename_i h
    exact mul_nonneg ((PinMass.natLaw d.sizes.ht hτ).prob _ h.2.1) (le_max_right _ _)
  · exact le_rfl

theorem pinFar_le (hr' : r ≤ 1/3) :
    d.pinFar w x Y hτ ≤ ∑ p ∈ d.allPairs, d.pinCost w x Y hτ p := by
  have sub : E d.C x ⊆ d.labels := by
    intro e he
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ((memE ..).mp he).1.2⟩
  have pin : (PinMass.natLaw d.sizes.ht hτ).S ⊆ Icc 2 d.C.L :=
    fun _ hl => mem_Icc.mpr (d.pin_range hτ hr' hl)
  rw [allPairs,sum_product,sum_comm,pinFar]
  conv_rhs => arg 1; rw [labels]
  rw [sum_product]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i hj
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg pin fun _ _ _ =>
      sum_nonneg fun _ _ => d.pinCost_nn ..)
    unfold Law.avg
    refine sum_le_sum fun l hl => ?_
    change l ∈ PinMass.levels r d.C.τ at hl
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => d.pinCost_nn ..)
    exact sum_le_sum fun e he => by simp [pinCost, hj, hl, he, mul_ite]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => d.pinCost_nn ..

theorem pinFar_mean {K J H : ℕ} {c a t : ℝ} (ht : Tests d.g Y) (hf : fineClock d.C)
    (hs : d.screens K J) (s : d.MarginsOK K J H c a t)
    (hh : 0 < d.η) (he : d.screen.high = d.hot)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hm : d.g.m * d.C.ν ≤ d.δ^2)
    (hc : 1 - log r < d.clip * d.C.ν) (hκ : 1/d.δ^2 ≤ d.κ) :
    d.draw.dist.avg (fun u => d.pinFar u.1 u.2 Y hτ) ≤
      d.factor (3 / (PinMass.c d.δ r * r)) * d.bound K H t +
      d.allPairs.card * (d.penalty K H t * d.errorRate) := by
  refine le_trans (d.draw.dist.mono fun u _ => d.pinFar_le u.1 u.2 Y hτ hr')
    (d.reverse_expected ht hf hs s hh he hr hr' hτ hm hc hκ
      (fun v p z => d.pinCost v z Y hτ p) ?_)
  intro v _ p _ z hz
  unfold pinCost at hz ⊢
  split at hz
  · rename_i h
    simp only [h]
    obtain ⟨⟨hw,hi⟩,hl,hp,⟨hs',hk,hu,hv⟩,ho,hf'⟩ := h
    obtain ⟨h₁,h₂⟩ := d.pin_range hτ hr' hl
    obtain ⟨hm',hc'⟩ := (PinMass.mem_levels d.sizes.ht hτ).mp hl
    exact ⟨⟨ho,hk,hf',hp,hs',h₁,h₂,hm',hc',hw,fun j hj _ => hi j hj,hu,hv⟩,
      mul_le_mul_of_nonneg_right (PinMass.nat_weight_le d.sizes.ht hτ _) (le_max_right _ _)⟩
  · exact (lt_irrefl _ hz).elim

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.pin_range
#print axioms Traffic.V2.Dyadic.Data.pinFar_le
#print axioms Traffic.V2.Dyadic.Data.pinFar_mean
