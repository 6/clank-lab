import SortTotal

/-! A fixed price bound for each exceptional set and its average under a law. -/
namespace Traffic.V2.Dyadic.Data
open Finset
noncomputable section
variable (d : Data) {K J L : ℕ} {c a t : ℝ} {Y : Prices d.g.m}

def fund (Y : Prices d.g.m) (K L : ℕ) (a t : ℝ) (S : Finset (Fin d.g.m)) : ℝ :=
  2 * (d.b * base t + d.T.U * ∑ i ∈ S, d.capPrice Y K L a t i)

def funds (K L : ℕ) (t q : ℝ) : ℝ :=
  2 * (d.b * base t + d.T.U * q * ExRoads.bufferBound K L (base t) t)

theorem fund_nonneg (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t)
    (S : Finset (Fin d.g.m)) : 0 ≤ d.fund Y K L a t S := by
  have h := d.prices_on_rows ht r
  have hb : 0 ≤ d.b := le_trans (by norm_num) d.limits.1
  have hbase := (sum_nonneg fun i _ => h.small i).trans h.total
  exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg hb hbase)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => h.wide i)))

theorem weighted_fund (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t)
    {S p} (hr : d.Row K J S p) : WalkBudget.Weighted Y (d.fund Y K L a t S) p := by
  have h := d.prices_on_rows ht r
  have hb : 0 ≤ d.b := le_trans (by norm_num) d.limits.1
  have hu : (1 : ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  refine PriceAbs.weighted ht hr.grid S hb (d.limits.2.2.trans hu)
    h.small h.wide h.total ?_ ?_
  · intro i hi
    simpa only [ite_eq_right hi] using And.intro (hr.split i) (h.cap S p hr i)
  · intro i hi
    simpa only [ite_eq_left hi] using And.intro (hr.split i) (h.cap S p hr i)

theorem fund_le_funds (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t)
    (S : Finset (Fin d.g.m)) : d.fund Y K L a t S ≤ d.funds K L t 1 := by
  have h := d.prices_on_rows ht r
  unfold fund funds
  rw [mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) zero_le_two
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => h.wide i)).trans (d.sum_capPrice ht r)

/-- The random exceptional set needs only a uniform bound on its marginals. -/
theorem avg_fund_le_funds (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t)
    {α : Type} (A : Law α) (S : α → Finset (Fin d.g.m)) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ i, A.chance (fun x => i ∈ S x) ≤ q) :
    A.avg (fun x => d.fund Y K L a t (S x)) ≤ d.funds K L t q := by
  have h := d.prices_on_rows ht r
  refine (PriceAbs.avg_allowance (b := d.b) (B := base t) A S
    (Nat.cast_nonneg d.T.U) h.wide hs).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (d.sum_capPrice ht r)
      (mul_nonneg (Nat.cast_nonneg _) hq))) zero_le_two

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fund_nonneg
#print axioms Traffic.V2.Dyadic.Data.weighted_fund
#print axioms Traffic.V2.Dyadic.Data.fund_le_funds
#print axioms Traffic.V2.Dyadic.Data.avg_fund_le_funds
