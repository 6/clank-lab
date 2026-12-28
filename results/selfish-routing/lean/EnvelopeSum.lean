import Envelopes

/-! Charge the buffer window only for a site in the marked set.
The average of the full ordinary term stays independent of U. -/
namespace Traffic.V2.Dyadic.Data
open Finset ExRoads
open scoped Classical
noncomputable section
variable (d : Data) {K J L : ℕ} {c a t : ℝ} {Y : Prices d.g.m}

def capPrice (Y : Prices d.g.m) (K L : ℕ) (a t : ℝ) :=
  ExRoads.C d.g Y (Ordered.envelope d.g Y t) K L a (base t) t

theorem from_windows (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t)
    (h : ∀ S p, d.Row K J S p → ∀ i : Fin d.g.m, L+2*K ≤ i.val →
      Y.price p i ≤ d.capPrice Y K L a t i) :
    d.PricesOnRows K J Y (Ordered.envelope d.g Y t) (d.capPrice Y K L a t) (base t) := by
  have w := canonical_envelope ht d.tick_bounds.2.2 r.top
  have ht0 := d.g.pos.trans_le (d.g.least _ r.gt)
  refine ⟨w.nn, C_nonneg K L w.nn w.total ht0, w.total, ?_⟩
  intro S p hp i
  split
  · rcases le_or_gt (L+2*K) i.val with hi|hi
    · exact h S p hp i hi
    · exact (Row.ordinary d hp ht r i (Or.inr hi)).trans (le_C K L w.nn w.total ht0 i)
  next hi => exact Row.ordinary d hp ht r i (Or.inl hi)

theorem sum_capPrice (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t) :
    (∑ j, d.capPrice Y K L a t j) ≤ bufferBound K L (base t) t :=
  ordered_sum_C_le K L ht d.tick_bounds.2.2 r.fine r.ga r.at' r.top

theorem sum_from_prices (ht : Tests d.g Y) (hs : d.screens K J)
    (r : d.MarginsOK K J L c a t)
    (h : d.PricesOnRows K J Y (Ordered.envelope d.g Y t) (d.capPrice Y K L a t) (base t)) :
    d.spent Y d.good ≤ d.bound K L t := by
  refine (d.spent_bound ht hs h).trans ?_
  rw [← mul_sum]
  have hr : 0 ≤ d.risk K := by unfold risk; positivity
  have hb := d.T.step_pos.le.trans d.tick_bounds.2.1
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (d.sum_capPrice ht r) (Nat.cast_nonneg _)) hr)
    (by positivity)) _

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.from_windows
#print axioms Traffic.V2.Dyadic.Data.sum_capPrice
#print axioms Traffic.V2.Dyadic.Data.sum_from_prices
