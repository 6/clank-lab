import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The coefficient of X^(α−e_j) in ∑_a X_a ∂_j F_a.
Functions on natural multiindices represent the coefficient arrays of the F_a. -/

namespace VeroneseEuler

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiindex of the source monomial contributing from the a-th form. -/
def predecessor (α : ι → ℕ) (a j : ι) : ℕ :=
  α j - if a = j then 1 else 0

/-- Differentiation brings the j-th exponent down from that source monomial. -/
def output (α : ι → ℕ) (c : ι → ℚ) (j : ι) : ℚ :=
  ∑ a, (predecessor α a j : ℚ) * c a

/-- The missing coefficient outside the support is extended by zero. -/
def selected (F : ι → (ι → ℕ) → ℚ) (α : ι → ℕ) (a : ι) : ℚ :=
  if 0 < α a then F a (predecessor α a) else 0

theorem coefficient_formula (α : ι → ℕ) (c : ι → ℚ)
    (hz : ∀ a, α a = 0 → c a = 0) (j : ι) :
    output α c j = (α j : ℚ) * (∑ a, c a) - c j := by
  unfold output
  calc
    ∑ a, (predecessor α a j : ℚ) * c a =
        ∑ a, ((α j : ℚ) * c a - if a = j then c a else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = j
      · subst a
        by_cases hzero : α j = 0
        · simp [predecessor, hzero, hz j hzero]
        · have hpos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hzero
          simp [predecessor, Nat.cast_sub hpos, sub_mul]
      · simp [predecessor, h]
    _ = (α j : ℚ) * (∑ a, c a) - c j := by
      simp [Finset.sum_sub_distrib, Finset.mul_sum]

theorem sum_output (d : ℕ) (α : ι → ℕ) (c : ι → ℚ)
    (hdeg : ∑ j, α j = d + 1) (hz : ∀ a, α a = 0 → c a = 0) :
    ∑ j, output α c j = (d : ℚ) * (∑ a, c a) := by
  have hcast : (∑ j, (α j : ℚ)) = (d : ℚ) + 1 := by exact_mod_cast hdeg
  calc
    ∑ j, output α c j = ∑ j, ((α j : ℚ) * (∑ a, c a) - c j) :=
      Finset.sum_congr rfl (fun j _ => coefficient_formula α c hz j)
    _ = (∑ j, (α j : ℚ)) * (∑ a, c a) - (∑ j, c j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (d : ℚ) * (∑ a, c a) := by rw [hcast]; ring

theorem recover (d : ℕ) (hd : d ≠ 0) (α : ι → ℕ) (c : ι → ℚ)
    (hdeg : ∑ j, α j = d + 1) (hz : ∀ a, α a = 0 → c a = 0) :
    (∑ a, c a) = (∑ j, output α c j) / (d : ℚ) ∧
    ∀ j, c j = (α j : ℚ) * ((∑ i, output α c i) / (d : ℚ)) - output α c j := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have ht : (∑ a, c a) = (∑ j, output α c j) / (d : ℚ) := by
    apply (eq_div_iff hdq).2
    rw [sum_output d α c hdeg hz, mul_comm]
  refine ⟨ht, ?_⟩
  intro j
  rw [← ht, coefficient_formula α c hz j]
  ring

theorem all_coefficients_zero (d : ℕ) (hd : d ≠ 0) (F : ι → (ι → ℕ) → ℚ)
    (hg : ∀ α : ι → ℕ, (∑ j, α j) = d + 1 →
      ∀ j, 0 < α j → output α (selected F α) j = 0) :
    ∀ a (β : ι → ℕ), (∑ j, β j) = d → F a β = 0 := by
  intro a β hb
  let α : ι → ℕ := fun j => β j + if a = j then 1 else 0
  have hdeg : (∑ j, α j) = d + 1 := by simp [α, Finset.sum_add_distrib, hb]
  have hz : ∀ j, α j = 0 → selected F α j = 0 := by
    intro j h
    simp [selected, h]
  have houtput : ∀ j, output α (selected F α) j = 0 := by
    intro j
    by_cases hj : 0 < α j
    · exact hg α hdeg j hj
    · have hj0 : α j = 0 := Nat.eq_zero_of_not_pos hj
      rw [coefficient_formula α _ hz j, hz j hj0, hj0]
      simp
  have hsum : (∑ j, output α (selected F α) j) = 0 := by simp [houtput]
  have recov := (recover d hd α (selected F α) hdeg hz).2 a
  have hpred : predecessor α a = β := by
    funext j
    simp [predecessor, α]
  have hpos : 0 < α a := by simp [α]
  simpa [hsum, houtput, selected, hpos, hpred] using recov

#print axioms coefficient_formula
#print axioms sum_output
#print axioms recover
#print axioms all_coefficients_zero

end VeroneseEuler
