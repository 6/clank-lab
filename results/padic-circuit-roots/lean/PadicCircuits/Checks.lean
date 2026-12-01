import PadicCircuits.RootCount

/-! A nonempty instance of the original statement. Over ℚ₃ the polynomial
(X−1)(X−4) has two distinct nonsingular roots with first digit one. -/

namespace LocalFewnomial

open scoped BigOperators Matrix
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def exponents (k : Fin 3) (_ : Fin 1) : ℤ := ![0, 1, 2] k

private noncomputable def quadratic : CircuitSystem 3 1 where
  exponent := exponents
  coefficient := fun _ k ↦ ![4, -5, 1] k
  distinct := by
    intro a b h
    have h0 := congrFun h (0 : Fin 1)
    fin_cases a <;> fin_cases b <;> norm_num [exponents] at h0 <;> rfl
  used := by
    intro k
    refine ⟨0, ?_⟩
    fin_cases k <;> norm_num

private def point (a : ℚ_[3]) : Fin 1 → ℚ_[3] := fun _ ↦ a

example : ∃ F : CircuitSystem 3 1, ∃ roots : Finset (Fin 1 → ℚ_[3]),
    roots.card = 2 ∧ ∀ x ∈ roots, F.eligible x := by
  classical
  have hne : point 1 ≠ point 4 := by
    intro h
    have h0 := congrFun h (0 : Fin 1)
    norm_num [point] at h0
  have hfour : PhaseOne (4 : ℚ_[3]) :=
    ⟨by norm_num, 0, 1, by simp, by norm_num⟩
  refine ⟨quadratic, {point 1, point 4}, by simp [hne], ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · refine ⟨fun _ => phaseOne_one, fun _ => ?_, ?_⟩ <;>
      norm_num [CircuitSystem.value, CircuitSystem.jacobian, Matrix.det_fin_one, monomial,
        quadratic, exponents, point, Fin.sum_univ_succ]
  · refine ⟨fun _ => hfour, fun _ => ?_, ?_⟩ <;>
      norm_num [CircuitSystem.value, CircuitSystem.jacobian, Matrix.det_fin_one, monomial,
        quadratic, exponents, point, Fin.sum_univ_succ]

end LocalFewnomial
