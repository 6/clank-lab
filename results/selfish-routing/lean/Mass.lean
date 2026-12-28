import Events

/-! The terminal excess pays for all executed steps, including omitted ones. -/
namespace Traffic.V2
noncomputable section
open Finset Curl

variable {g : Grid}

namespace Walk
variable (T : Walk g)

def kept : ℝ := ∑ r ∈ range T.count, T.keep r * T.step r

def over : ℝ := ∑ i, max 0 (T.row T.count i - 1)

theorem balance (k : ℕ) :
    ∑ i, T.row k i = ∑ i, T.start i + ∑ r ∈ range k, T.step r := by
  induction k with
  | zero => simp [T.first]
  | succ k ih =>
    rw [next]
    simp only [Pi.add_apply, sum_add_distrib, ih, sum_range_succ, add_assoc]
    simp [bump]

theorem accounting (ht : T.Good) :
    T.loss * g.m = (g.m : ℝ) + T.over - T.kept := by
  have hm : (0 : ℝ) < g.m := by exact_mod_cast g.phases
  have hh : g.has T.start := T.first ▸ ht.grid 0 (by omega)
  have hs : ∑ i, max 0 (T.start i - g.s) = ∑ i, T.start i - g.m * g.s := by
    simp_rw [max_eq_right (sub_nonneg.mpr (g.least _ (hh _)))]
    simp [sum_sub_distrib]
  have hf : ∑ i, max 0 (1 - T.row T.count i) =
      (g.m : ℝ) + T.over - ∑ i, T.row T.count i := by
    have he (x : ℝ) : max 0 (1 - x) = 1 + max 0 (x - 1) - x := by
      rcases le_total x 1 with h|h
      · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
        ring
    simp [he, over, sum_sub_distrib, sum_add_distrib]
  have hk : (∑ r ∈ range T.count, (1 - T.keep r) * (T.step r / g.m)) * g.m =
      (∑ r ∈ range T.count, T.step r) - T.kept := by
    rw [sum_mul, kept, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
    ring
  simp only [loss, excess, flat, hs, hf, add_mul, div_mul_cancel₀ _ hm.ne', hk,
    T.balance]
  ring

end Walk

end
end Traffic.V2

#print axioms Traffic.V2.Walk.balance
#print axioms Traffic.V2.Walk.accounting

namespace Traffic.V2.Mixture
noncomputable section
open Finset
variable {g : Grid} (M : Mixture g)

/-- Missing sites may depend on the stage. Exceptions may depend on the site. -/
theorem mean_loss {ξ σ α : ℝ}
    (skip err : M.Ω → Fin g.m → ℝ)
    (charge : ∀ x ∈ M.S, (g.m : ℝ) + (M.T x).over - (M.T x).kept ≤
      (∑ i, skip x i) + ∑ i, (ξ + err x i))
    (perRow : ∀ x ∈ M.S, ∑ i, skip x i ≤ σ * g.m)
    (perSite : ∀ i, ∑ x ∈ M.S, M.μ x * err x i ≤ α) :
    M.mean Walk.loss ≤ σ + ξ + α := by
  have hm : (0 : ℝ) < g.m := by exact_mod_cast g.phases
  apply le_of_mul_le_mul_right _ hm
  rw [mean, sum_mul]
  calc
    _ ≤ ∑ x ∈ M.S, M.μ x * (σ * g.m + ∑ i, (ξ + err x i)) := by
      apply sum_le_sum
      intro x hx
      rw [mul_assoc, Walk.accounting _ (M.good x hx)]
      exact mul_le_mul_of_nonneg_left ((charge x hx).trans
        (add_le_add (perRow x hx) le_rfl)) (M.prob _ hx)
    _ = σ * g.m + ∑ i, (ξ + ∑ x ∈ M.S, M.μ x * err x i) := by
      simp_rw [mul_add, mul_sum]
      rw [sum_add_distrib, ← sum_mul, M.mass, one_mul, sum_comm (s := M.S)]
      congr 1
      apply sum_congr rfl
      intro i _
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, M.mass, one_mul]
    _ ≤ σ * g.m + ∑ _ : Fin g.m, (ξ + α) := by
      gcongr with i
      exact perSite i
    _ = _ := by simp; ring

/-- A deterministic interval of width at least 1-ξ suffices at every
eligible site with both central offsets and good outside counts.
Each bad pair or count is charged once, without independence. -/
theorem covered {ξ σ b c o u U : ℝ}
    (w skip left bad prev out : M.Ω → Fin g.m → ℝ)
    (hU : 0 ≤ U)
    (total : ∀ x ∈ M.S, ∑ i, w x i ≤ (M.T x).kept)
    (above : ∀ x ∈ M.S, ∀ i, max 0 ((M.T x).row (M.T x).count i - 1) ≤ U * left x i)
    (width : ∀ x ∈ M.S, ∀ i, 1 - ξ ≤ w x i + skip x i + bad x i + prev x i + out x i)
    (perRow : ∀ x ∈ M.S, ∑ i, skip x i ≤ σ * g.m)
    (tail : ∀ i, ∑ x ∈ M.S, M.μ x * left x i ≤ u)
    (thisBad : ∀ i, ∑ x ∈ M.S, M.μ x * bad x i ≤ b)
    (prevBad : ∀ i, ∑ x ∈ M.S, M.μ x * prev x i ≤ c)
    (outside : ∀ i, ∑ x ∈ M.S, M.μ x * out x i ≤ o) :
    M.sample.Covers (σ + ξ + (U*u + b + c + o)) := by
  apply M.covers
  refine M.mean_loss skip (fun x i => U * left x i + bad x i + prev x i + out x i)
    ?_ perRow ?_
  · intro x hx
    have he : ∑ i, (1 + max 0 ((M.T x).row (M.T x).count i - 1) - w x i) ≤
        ∑ i, (skip x i + (ξ + (U * left x i + bad x i + prev x i + out x i))) := by
      apply sum_le_sum
      intro i _
      linarith only [above x hx i, width x hx i]
    rw [sum_add_distrib]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at he ⊢
    unfold Walk.over
    linarith only [he, total x hx]
  · intro i
    simp only [mul_add, mul_left_comm (M.μ _) U, sum_add_distrib, ← mul_sum]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tail i) hU)
      (thisBad i)) (prevBad i)) (outside i)

end
end Traffic.V2.Mixture

#print axioms Traffic.V2.Mixture.mean_loss
#print axioms Traffic.V2.Mixture.covered
