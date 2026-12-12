import CyclicResultants.Open
import CyclicResultants.Separation
import CyclicResultants.Interp
import CyclicResultants.Nodes
import CyclicResultants.Chart
import CyclicResultants.Recover
import CyclicResultants.Specialize

/-! The generic monic reciprocal prediction, with a nonempty open in coefficient space. -/
open Polynomial
namespace SZ

theorem generic : Claim := main_of_inputs {
  nodes := nodes
  chart := chart
  recover := recover
  specialize := specialize
  branch := Local.branch_of_interpolation (fun _ _ _ => interp)
}

theorem recovery (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (g : ℕ) (hg : 0 < g) :
    ∃ D : MvPolynomial (Fin g) K, D ≠ 0 ∧
      (∃ f : K[X], Pal g f ∧ MvPolynomial.eval (coeffs g f) D ≠ 0) ∧
      ∀ f q : K[X], Pal g f → Pal g q →
        MvPolynomial.eval (coeffs g f) D ≠ 0 → Counts g f q → f = q := by
  obtain ⟨D, hn, h⟩ := generic K g hg
  exact ⟨D, hn, nonempty_open hn, h⟩

end SZ
