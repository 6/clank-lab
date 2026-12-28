import FarMean
import PayCrossing

/-! Charge a pair at a time, holding one of the two sites fixed.
The fee and the number of pairs do not depend on any offset. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw Law
open scoped Classical
noncomputable section
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample)
    (x : Fin d.g.m → ℕ)

abbrev Duo := Keys.Label d.g.m × Keys.Label d.g.m
def labels := (univ : Finset (Fin d.g.m)) ×ˢ Icc 2 d.C.L
def allPairs := d.labels ×ˢ d.labels

def receipt (p : d.Duo) :=
  if d.good x ∧ Crossing d.C x (k d.N w.1) (L d.R w.1 + w.2.1) p.1 p.2 then
    value d.C x Y (z d.T.Z w.2.2) (k d.N w.1) (L d.R w.1 + w.2.1) (d.q w.1) p.1 p.2
  else 0

theorem receipt_nonneg (p : d.Duo) (ht : Tests d.g Y) (hf : fineClock d.C)
    (hw : w ∈ d.Q.S) : 0 ≤ d.receipt Y w x p := by
  unfold receipt
  split
  · rename_i h
    exact (h.2.pays (d.q w.1) ht d.sizes.toRegular hf (d.prefix_mem w hw)).1
  · exact le_rfl

theorem receipts (ht : Tests d.g Y) (hf : fineClock d.C) (hw : w ∈ d.Q.S) :
    ∑ p ∈ d.allPairs, d.receipt Y w x p ≤ flag (d.good x) * d.advance Y x w := by
  by_cases hg : d.good x
  · have e (u j : ℕ) : d.allPairs.filter (fun p => Crossing d.C x u j p.1 p.2) =
        pairs d.C x u j := by
      ext ⟨a,b⟩
      rw [mem_filter, mem_pairs]
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
        ((memE d.C x a).mp h.left).1.2⟩, mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
        ((memE d.C x b).mp h.right).1.2⟩⟩
    rw [yes hg, one_mul]
    simp only [receipt, hg, true_and, ← sum_filter, e]
    exact pay_all (d.q w.1) ht d.sizes.toRegular hf (d.prefix_mem w hw) _ _
  · simp [receipt, hg, flag]

theorem refresh_bound (i : Fin d.g.m) (F G B : (Fin d.g.m → ℕ) → ℝ) (c b : ℝ)
    (hb : d.offsets.avg B ≤ b)
    (h : ∀ y ∈ d.offsets.S, d.P.avg (fun u => F (Function.update y i u)) ≤
      c * d.P.avg (fun u => G (Function.update y i u)) + B y) :
    d.offsets.avg F ≤ c * d.offsets.avg G + b := by
  rw [offsets, d.P.refresh i F, d.P.refresh i G]
  refine (d.offsets.mono h).trans ?_
  rw [Law.add, Law.scale]
  exact add_le_add le_rfl hb


theorem charge_mean {K J H : ℕ} {c a t A err : ℝ} (ht : Tests d.g Y)
    (hs : d.screens K J) (r : d.MarginsOK K J H c a t) (hh : 0 < d.η) (ha : 0 ≤ A)
    (hf : fineClock d.C) (F : DyadLaw.Sample → d.Duo → (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ v ∈ d.Q.S, ∀ p ∈ d.allPairs, d.offsets.avg (F v p) ≤
      d.fee A v.1 * d.offsets.avg (fun y => d.receipt Y v y p) + err) :
    d.draw.dist.avg (fun u => ∑ p ∈ d.allPairs, F u.1 p u.2) ≤
      d.factor A * d.bound K H t + d.allPairs.card * err := by
  apply d.far_mean Y ht hs r hh ha (fun v y => ∑ p ∈ d.allPairs, F v p y)
  intro v hv
  rw [Law.linear]
  refine (sum_le_sum (h v hv)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Law.linear, ← Law.scale]
  refine add_le_add (d.offsets.mono ?_) le_rfl
  intro y _
  have hν := d.sizes.hν
  have hfee : 0 ≤ d.fee A v.1 := by unfold fee; positivity
  rw [mul_left_comm (flag _)]
  exact mul_le_mul_of_nonneg_left (d.receipts Y v y ht hf hv) hfee

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.receipt_nonneg
#print axioms Traffic.V2.Dyadic.Data.receipts
#print axioms Traffic.V2.Dyadic.Data.refresh_bound
#print axioms Traffic.V2.Dyadic.Data.charge_mean
