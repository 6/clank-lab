import EnvelopeSum
import Surround
import LocalStretch

/-! Pay for an expensive site by copying only high slopes from the
preceding short window. The copied site itself costs at most one more. -/
namespace Traffic.V2.Dyadic.Data
open Finset ExRoads
open scoped Classical
noncomputable section
variable (d : Data) {K J L : ℕ} {c a t : ℝ} {Y : Prices d.g.m}

theorem Row.late {S p} (h : d.Row K J S p) (ht : Tests d.g Y)
    (r : d.MarginsOK K J L c a t) (i : Fin d.g.m) (hi : L+2*K ≤ i.val) :
    Y.price p i ≤ d.capPrice Y K L a t i := by
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  obtain ⟨H, _, gain⟩ := surround hi h.grid h.low h.high d.tick_bounds.1
    d.tick_bounds.2.1 r.bc r.ca r.at' r.top hu d.tick r.gc r.ga r.gt h.sparse
    r.width r.slack r.gap r.small ht
  let A := (strip d.g.m (i.val-K) i.val).filter fun j => d.b < p j
  have boundA : A.card ≤ J :=
    h.sparse _ _ (Nat.sub_le i.val K) i.isLt.le (by omega)
  have extra : (insert i A).card ≤ J+1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ boundA)
  refine gain.trans (price_le_C ht H (canonical_envelope ht d.tick_bounds.2.2 r.top) ?_
    rfl rfl rfl)
  refine localStretch ht H r.ga (d.tick_bounds.2.1.trans r.bc) r.ca
    (j := i) (K := K) rfl rfl (by omega) ?_ ?_ ?_ extra r.pay
  · intro j hj hk
    rw [surround_first hj hk]
  · intro j hk hj hjA
    have hji : j ≠ i := fun eq => hjA (eq.symm ▸ mem_insert_self _ _)
    have hlt : j.val < i.val := by
      have e : j.val ≠ i.val := fun he => hji (Fin.ext he)
      omega
    have hn : ¬ d.b < p j := fun hh => hjA (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_strip.mpr ⟨hk,hlt⟩,hh⟩))
    rw [surround_second hk hlt, ite_eq_right hn]
  · intro j hj he
    have hn : j ≠ i := by rintro rfl; omega
    rw [surround_from (by omega), ite_eq_right hn, ite_eq_left he]

theorem prices_on_rows (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t) :
    d.PricesOnRows K J Y (Ordered.envelope d.g Y t) (d.capPrice Y K L a t) (base t) :=
  d.from_windows ht r fun _ _ h => Row.late d h ht r

/-- Total gain over all advances and scales, with one prefix average.
The bound contains neither the number of stages nor the speed mesh. -/
theorem sort_total (ht : Tests d.g Y) (hs : d.screens K J)
    (r : d.MarginsOK K J L c a t) : d.spent Y d.good ≤ d.bound K L t :=
  d.sum_from_prices ht hs r (d.prices_on_rows ht r)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Row.late
#print axioms Traffic.V2.Dyadic.Data.prices_on_rows
#print axioms Traffic.V2.Dyadic.Data.sort_total
