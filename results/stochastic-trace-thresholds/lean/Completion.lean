import Extension
import Leaves

open scoped BigOperators

namespace Suleimanova

/-- Only the two general odd/even diagonal construction obligations remain. -/
theorem main_of_geometric_inputs (rotation : PrescribedLastDiagonal)
    (induction : PrescribedLastDiagonal → EvenCenteredDiagonal) : Claim :=
  main_of_inputs ⟨rotation, induction, one_coordinate_extension, odd_centered_unit_peak⟩

/-- Every odd order at least three has an obstruction at each smaller margin. -/
theorem odd_trace_margin_is_necessary (m : ℕ) (hodd : Odd (m + 2))
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / ((m : ℝ) + 2)) :
    ¬ ∃ A, Realizes (spike m δ) A :=
  obstruction_of_peak odd_centered_unit_peak m hodd δ hδ₀ hδ

/-- The realized trace is the list's trace. -/
theorem realized_trace {m : ℕ} {b : Fin m → ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : Realizes b A) :
    ∑ i, A i i = 1 - ∑ k, b k := by
  rcases hA with ⟨_, _, _, _, U, hU, hentry⟩
  simp only [hentry, Finset.sum_sub_distrib, weightedGram, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_comm]
  have hGram : ∑ k, ∑ i, b k * U k i * U k i = ∑ k, b k := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, ← Finset.mul_sum, hU.orthonormal, ite_true, mul_one]
  rw [hGram, div_eq_mul_inv, one_mul, mul_inv_cancel₀ (by positivity)]

theorem two_dimensional_frame (b : Fin 1 → ℝ) :
    ∃ U, CenteredFrame 1 U ∧ ∀ i, weightedGram b U i i = b 0 / 2 := by
  let empty : Fin 0 → Fin 1 → ℝ := fun i => i.elim0
  have hempty : CenteredFrame 0 empty := ⟨fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨U, hU, hfirst, hlast⟩ := one_coordinate_extension 0 b 0 empty hempty
  refine ⟨U, hU, Fin.lastCases ?_ (fun i => ?_)⟩
  · rw [hlast]
    norm_num
  · rw [hfirst]
    simp [weightedGram]

theorem even_two_control : ∃ A, Realizes (fun _ : Fin 1 => (1 : ℝ)) A := by
  obtain ⟨U, hU, hdiag⟩ := two_dimensional_frame (fun _ : Fin 1 => (1 : ℝ))
  exact ⟨_, stochastic_bridge _ (fun _ => by norm_num) hU (fun i => by rw [hdiag]; norm_num)⟩

theorem odd_three_boundary : ∃ A, Realizes (spike 1 (1 / 3)) A := by
  let b : Fin 2 → ℝ := spike 1 (1 / 3)
  have hp : b 1 = 0 := by norm_num [b, spike]
  have h0 : b 0 = 2 / 3 := by norm_num [b, spike]
  have hindex (i : Fin 1) : (1 : Fin 2).succAbove i = 0 := by
    rw [show i = 0 from Subsingleton.elim _ _]
    decide
  obtain ⟨U, hU, hdiag⟩ := two_dimensional_frame (fun k => b ((1 : Fin 2).succAbove k))
  obtain ⟨V, hV, hfirst, hlast⟩ := one_coordinate_extension 1 b 1 U hU
  have hb (i : Fin 2) : 0 ≤ b i := by
    by_cases hi : i = 0 <;> norm_num [b, spike, hi]
  refine ⟨_, stochastic_bridge b hb hV (Fin.lastCases ?_ (fun i => ?_))⟩
  · rw [hlast, hp]
    norm_num
  · rw [hfirst, hdiag, hindex, hp, h0]
    norm_num

theorem odd_three_below_boundary :
    ¬ ∃ A, Realizes (spike 1 (1 / 4)) A :=
  odd_trace_margin_is_necessary 1 (by decide) (1 / 4) (by norm_num) (by norm_num)

#print axioms main_of_geometric_inputs
#print axioms odd_trace_margin_is_necessary
#print axioms realized_trace
#print axioms even_two_control
#print axioms odd_three_boundary
#print axioms odd_three_below_boundary
#print axioms median_compensation_clamp

end Suleimanova
