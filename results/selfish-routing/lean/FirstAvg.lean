import WalkBudget
import CutCost
import Curl
import Law

/-! Average payment at the first eligible index along a prefix line. -/
namespace Traffic.V2.FirstAvg
noncomputable section
open Finset

variable {g : Grid} {Y : Prices g.m} {Z D : ℕ} {P : ℝ}
    {e : ℕ → Fin g.m} {E : Finset ℕ} {u : Profile g.m}

/-- The bump size is the prefix length times the grid step. -/
def T (g : Grid) (Y : Prices g.m) (D : ℕ) (e : ℕ → Fin g.m) (u : Profile g.m)
    (z i : ℕ) : ℝ :=
  Curl.T Y (WalkBudget.line D g.s u z) (e i) (D * g.s)

theorem range_nonempty (hZ : (Z : ℝ) * g.s = 1 / 4) : (range Z).Nonempty := by
  refine ⟨0, mem_range.mpr (Nat.pos_of_ne_zero ?_)⟩
  intro hz
  rw [hz] at hZ
  norm_num at hZ

variable (h : Tests g Y) (hZ : (Z : ℝ) * g.s = 1 / 4)
    (hP : 0 ≤ P) (he : ∀ i ∈ E, D ≤ (e i).val)
    (hg : ∀ z ≤ Z, g.has (WalkBudget.line D g.s u z))
    (hr : ∀ i ∈ E, ∀ z < Z,
      g.has (WalkBudget.bump (e i) (D * g.s) (WalkBudget.line D g.s u z)))
    (hb : ∀ z ≤ Z, WalkBudget.Weighted Y P (WalkBudget.line D g.s u z))
    (hb' : ∀ i ∈ E, ∀ z < Z,
      WalkBudget.Weighted Y P
        (WalkBudget.bump (e i) (D * g.s) (WalkBudget.line D g.s u z)))

include h hZ hP he hg hr hb hb'

/-- Eligibility is fixed across the line, so a single site budget suffices. -/
theorem first_avg :
    (∑ z ∈ range Z, CutCost.first E (T g Y D e u z)) / (Z : ℝ) ≤ 12 * P * g.s := by
  by_cases hE : E.Nonempty
  · have hi := E.min'_mem hE
    simp only [CutCost.first, dite_eq_left hE]
    exact WalkBudget.site_budget h hZ (e (E.min' hE)) (he _ hi) hg (hr _ hi) hb (hb' _ hi)
  · simp only [CutCost.first, dite_eq_right hE, sum_const_zero, zero_div]
    exact mul_nonneg (mul_nonneg (by norm_num) hP) g.pos.le

/-- The same bound under the uniform law on the sampled prefixes. -/
theorem first_uniform :
    (Law.uniform (range Z) (range_nonempty hZ)).avg
      (fun z => CutCost.first E (T g Y D e u z)) ≤ 12 * P * g.s := by
  simp only [Law.avg, Law.uniform, card_range, ← Finset.mul_sum, one_div]
  rw [mul_comm, ← div_eq_mul_inv]
  exact first_avg h hZ hP he hg hr hb hb'

end
end Traffic.V2.FirstAvg

#print axioms Traffic.V2.FirstAvg.first_avg
#print axioms Traffic.V2.FirstAvg.first_uniform
