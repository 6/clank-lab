import SparseRows
import PriceAbs
import TurnCost

/-! Sum all sorting gains, averaging over the prefix and offsets.
Both envelopes are fixed before the offsets are sampled. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule Law
open scoped Classical
noncomputable section
variable (d : Data) {K J : ℕ} {Y : Prices d.g.m}

structure PricesOnRows (K J : ℕ) (Y : Prices d.g.m) (W F : Profile d.g.m) (B : ℝ) : Prop where
  small : ∀ i, 0 ≤ W i
  wide : ∀ i, 0 ≤ F i
  total : ∑ i, W i ≤ B
  cap : ∀ S p, d.Row K J S p → ∀ i, Y.price p i ≤ if i ∈ S then F i else W i

theorem spent_bound (ht : Tests d.g Y) (hs : d.screens K J)
    {W F : Profile d.g.m} {B : ℝ} (h : d.PricesOnRows K J Y W F B) :
    d.spent Y d.good ≤ allowance d.T.D d.g.m d.b d.T.U (d.b*B)
      (d.risk K * d.g.m) (d.risk K * ∑ i, d.T.U * F i) := by
  have hb : 0 ≤ d.b := le_trans (by norm_num) d.limits.1
  have hu : (1 : ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  have hbU := d.limits.2.2.trans hu
  have ha := mul_nonneg hb ((sum_nonneg fun i _ => h.small i).trans h.total)
  have hf (i : Fin d.g.m) := mul_nonneg (Nat.cast_nonneg d.T.U) (h.wide i)
  refine d.mean Y d.good (d.charged K) (d.chance_charged K) ha hb _ hf ?_
  intro x _ hx
  let S := d.charged K x
  have he : (S.card:ℝ) ≤ d.g.m := by
    exact_mod_cast (show S.card ≤ d.g.m by simpa using card_le_univ S)
  have rows (b : Stage) {l : ℕ} (hl : l ≤ d.T.Z) {j : ℕ} (hj : j ≤ (path d.C (shift d.T.s b l) x).count) :=
    d.row hs hx (shift d.T.s b l) (d.T.z_range hl) (d.T.z_grid _ hl) hj
  refine d.budget x Y ht ha (sum_nonneg fun i _ => hf i) he ?_ ?_ ?_
  · exact count_mul_le_split d.C (shift d.T.s d.first 0) x S d.sizes.toRegular
      (d.T.z_grid _ (Nat.zero_le _)) hb ((rows d.first (Nat.zero_le _) le_rfl).split)
  · intro l hl j hj
    have hr := rows d.first hl (j := j) hj
    rw [← mul_sum]
    refine PriceAbs.weighted ht hr.grid S hb hbU h.small h.wide h.total ?_ ?_
    · intro i hi
      simpa only [ite_eq_right hi, ite_eq_right (show i ∉ d.charged K x from hi)] using And.intro (hr.split i) (h.cap S _ hr i)
    · intro i hi
      simpa only [ite_eq_left hi, ite_eq_left (show i ∈ d.charged K x from hi)] using And.intro (hr.split i) (h.cap S _ hr i)
  · intro l hl
    exact paid_le_split d.C (shift d.T.s d.last l) x Y W S F d.sizes.toRegular
      (d.T.z_grid _ hl.le) hb h.small (fun i _ => h.wide i) h.total
      (fun _ hj => h.cap S _ (rows d.last hl.le hj) _)
      (rows d.last hl.le le_rfl).split

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.spent_bound
