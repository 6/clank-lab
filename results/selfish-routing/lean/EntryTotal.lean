import EntryRow

/-! Sum the charges at the beginning of the pin interval. Only the
contribution of the exceptional sites has a factor U/r. -/
namespace Traffic.V2.Dyadic.Data
open Finset ExRoads Schedule Real
open scoped Classical
noncomputable section

variable (d : Data) {Y : Prices d.g.m} {w : DyadLaw.Sample} {r A : ℝ}
    {K J L : ℕ} {c a t : ℝ}

def entryBudget (K L : ℕ) (t r : ℝ) :=
  3 * base t + (d.T.U/r) * (d.risk K * bufferBound K L (base t) t)

theorem entry_total (ht : Tests d.g Y) (hw : w ∈ d.Q.S) (hs : d.screens K J)
    (m : d.MarginsOK K J L c a t) (hτ : d.C.τ ≤ r/6)
    (hrow : ∀ S p, d.Row K J S p → (∀ i : Fin d.g.m, d.C.D ≤ i.val → i ∉ S → p i ≤ 3*r) →
      (∑ i : Fin d.g.m, if d.C.D ≤ i.val ∧ r ≤ p i then max (-Y.price p i) 0 else 0) ≤
        3 * base t + (d.T.U/r) * ∑ i ∈ S, d.capPrice Y K L a t i) :
    d.offsets.avg (fun x => ∑ i, d.entrySite Y w r i x) ≤ d.entryBudget K L t r := by
  have hr : 0 < r := by linarith [d.sizes.ht]
  have hF := (d.prices_on_rows ht m).wide
  have hrisk : 0 ≤ d.risk K := by unfold risk; positivity
  let cost (x : Fin d.g.m → ℕ) :=
    3 * base t + (d.T.U/r) * ∑ i ∈ d.charged K x, d.capPrice Y K L a t i
  refine le_trans (b := d.offsets.avg cost) (d.offsets.mono ?_) ?_
  · intro x _
    by_cases hx : d.good x
    · simpa only [entrySite, hx, true_and, cost] using
        hrow _ _ (d.entry_row hs hx hw r) (d.entry_small hτ w)
    · have hb : 0 ≤ base t := (sum_nonneg (fun i _ =>
        (d.prices_on_rows ht m).small i)).trans (d.prices_on_rows ht m).total
      have hn := sum_nonneg (s := d.charged K x) (fun i _ => hF i)
      simp only [entrySite, hx, false_and, and_false, ite_false, sum_const_zero, cost]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) hn)
  · unfold cost entryBudget
    rw [Law.add, Law.const, Law.scale]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((rare d.offsets _ (d.chance_charged K) hF).trans
        (mul_le_mul_of_nonneg_left (d.sum_capPrice ht m) hrisk)) (by positivity)) _

def pinnedStart (Y : Prices d.g.m) (w : DyadLaw.Sample) (hτ : d.C.τ ≤ r/6)
    (x : Fin d.g.m → ℕ) :=
  ∑ i, (PinMass.natLaw d.sizes.ht hτ).avg (d.pinSite Y w r i x)

theorem start_total (Y : Prices d.g.m) (w : DyadLaw.Sample)
    (hf : fineClock d.C) (hτ : d.C.τ ≤ r/6) (hr : r ≤ 1/3)
    (hh : d.screen.high = d.hot) (hA : 0 ≤ A)
    (cap : ∀ l ∈ PinMass.levels r d.C.τ, (PinMass.natLaw d.sizes.ht hτ).μ l ≤
      A * ∑ u ∈ d.P.S, if d.entryBand r u l then d.P.μ u else 0)
    (cool : ∀ l ∈ PinMass.levels r d.C.τ, ∀ u ∈ d.P.S, d.entryBand r u l → ¬d.hot u) :
    d.offsets.avg (d.pinnedStart Y w hτ) ≤
      A * d.offsets.avg (fun x => ∑ i, d.entrySite Y w r i x) := by
  unfold pinnedStart
  rw [d.offsets.linear univ (fun i x => (PinMass.natLaw d.sizes.ht hτ).avg
      (d.pinSite Y w r i x)), d.offsets.linear univ (d.entrySite Y w r), mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : d.C.D ≤ i.val
  · exact d.pin_entry_avg Y w hf hτ hr hi hh hA cap cool
  · unfold pinSite entrySite
    simp [hi]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.entry_total
#print axioms Traffic.V2.Dyadic.Data.start_total
