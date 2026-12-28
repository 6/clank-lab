import SortTotal

/-! Entry prices on a common row. -/
namespace Traffic.V2.Dyadic.Data
open Finset ExRoads
open scoped Classical
noncomputable section

variable (d : Data) {K J L : ℕ} {c a t r : ℝ} {Y : Prices d.g.m}
  {S : Finset (Fin d.g.m)} {p : Profile d.g.m}

/-- Delay the bottom profile by the stamp excess at the end of the initial
block. Every site of the remaining row can then be served in full. -/
theorem Row.signed_tail (h : d.Row K J S p) (ht : Tests d.g Y) :
    0 ≤ ∑ i : Fin d.g.m, if d.C.D ≤ i.val then p i * Y.price p i else 0 := by
  have hd : d.C.D ≤ d.g.m := Nat.le_add_right d.T.D (DyadLaw.n d.N)
  let cuts : Cuts d.g.m := ⟨d.C.D, d.C.D, d.C.D, le_rfl, le_rfl, hd⟩
  let q := flat d.g.m d.g.s
  have hq : d.g.has q := fun _ => d.g.botMem
  have diff (j k : ℕ) (hj : j ≤ k) (hk : k ≤ d.g.m) :
      stamp p j - stamp q j ≤ stamp p k - stamp q k := by
    have hs : stamp q k - stamp q j ≤ stamp p k - stamp p j :=
      Ordered.stretch_le hj hk (fun i _ _ => d.g.least _ (h.grid i))
    linarith only [hs]
  have H := tail_test ht cuts hq h.grid (fun j hj => diff j _ hj hd)
    (fun j hj hm => diff _ j hj hm)
  rw [← cuts.sum_tail (fun i => p i * (Y.price p i - Y.price q i))] at H
  rw [show Y.price q = flat d.g.m 0 from ht.2.1] at H
  simpa only [flat, sub_zero, cuts] using H

/-- At entry, ordinary slopes need a bound only after the initial block.
The exceptional slopes pay the full buffer price on the marked set. -/
theorem entry_price (hr : 0 < r) (ht : Tests d.g Y)
    (hm : d.MarginsOK K J L c a t) (h : d.Row K J S p)
    (hs : ∀ i : Fin d.g.m, d.C.D ≤ i.val → i ∉ S → p i ≤ 3*r) :
    (∑ i : Fin d.g.m, if d.C.D ≤ i.val ∧ r ≤ p i then max (-Y.price p i) 0 else 0)
      ≤ 3 * base t + (d.T.U / r) * ∑ i ∈ S, d.capPrice Y K L a t i := by
  let W := Ordered.envelope d.g Y t
  let F := d.capPrice Y K L a t
  have e := d.prices_on_rows ht hm
  let A := fun i => 3*r * W i + d.T.U * (if i ∈ S then F i else 0)
  have hn (i) : 0 ≤ A i := by
    refine add_nonneg (mul_nonneg (by positivity) (e.small i))
      (mul_nonneg (Nat.cast_nonneg _) ?_)
    split
    · exact e.wide i
    · exact le_rfl
  have hu (i : Fin d.g.m) (hi : d.C.D ≤ i.val) : p i * Y.price p i ≤ A i := by
    have hp := d.g.pos.le.trans (d.g.least _ (h.grid i))
    unfold A
    by_cases hmemb : i ∈ S
    · rw [ite_eq_left hmemb]
      exact (mul_le_mul_of_nonneg_left (Row.late d h ht hm i (hm.fit.trans hi)) hp).trans
        ((mul_le_mul_of_nonneg_right (h.high i) (e.wide i)).trans
          (le_add_of_nonneg_left (mul_nonneg (by positivity) (e.small i))))
    · rw [ite_eq_right hmemb, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (Row.ordinary d h ht hm i (Or.inl hmemb)) hp).trans
        (mul_le_mul_of_nonneg_right (hs i hi hmemb) (e.small i))
  have point (i : Fin d.g.m) :
      r * (if d.C.D ≤ i.val ∧ r ≤ p i then max (-Y.price p i) 0 else 0) +
        (if d.C.D ≤ i.val then p i * Y.price p i else 0) ≤ A i := by
    by_cases hi : d.C.D ≤ i.val
    · rw [ite_eq_left hi]
      split
      next hri =>
        rcases le_total 0 (Y.price p i) with hy | hy
        · rw [max_eq_right (neg_nonpos.mpr hy), mul_zero, zero_add]
          exact hu i hi
        · rw [max_eq_left (neg_nonneg.mpr hy)]
          have aux := mul_le_mul_of_nonneg_right hri.2 (neg_nonneg.mpr hy)
          linarith only [aux, hn i]
      · rw [mul_zero, zero_add]
        exact hu i hi
    · simp only [hi, false_and, ite_false, mul_zero, zero_add]
      exact hn i
  have bound : ∑ i, A i ≤ 3*r * base t + d.T.U * ∑ i ∈ S, F i := by
    unfold A
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    simpa [filter_mem_eq_inter] using
      add_le_add (mul_le_mul_of_nonneg_left e.total (show 0 ≤ 3*r by positivity))
        (le_refl ((d.T.U : ℝ) * ∑ i ∈ S, F i))
  have H := (sum_le_sum (s := univ) (fun i _ => point i)).trans bound
  rw [sum_add_distrib, ← mul_sum] at H
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, ← mul_assoc r, mul_comm r (3 : ℝ), ← mul_assoc r,
    mul_comm r ((d.T.U : ℝ) / r), div_mul_cancel₀ _ hr.ne']
  exact (le_add_of_nonneg_right (Row.signed_tail d h ht)).trans H

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Row.signed_tail
#print axioms Traffic.V2.Dyadic.Data.entry_price
