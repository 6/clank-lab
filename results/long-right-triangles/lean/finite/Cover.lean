import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Two finite consequences used in Appendix C. -/
namespace Graham
open Finset Filter Topology

/-- Apply to the permutation action on a finite orbit.
Taking roots in the acting group suffices, without a choice of coset representatives. -/
theorem finite_action {K X : Type} [Group K] [Group X] [Finite X]
    (roots : ∀ n : ℕ, 0 < n → ∀ u : K, ∃ v, v^n = u)
    (ρ : K →* X) (u : K) : ρ u = 1 := by
  let := Fintype.ofFinite X
  obtain ⟨v,rfl⟩ := roots (Fintype.card (X)) Fintype.card_pos u
  rw [map_pow,pow_card_eq_one]

/-- Apply to m(2r|Re u|) with level exp(-H).
The only averaging input is the limit on arbitrary translates of a
single sequence of nonempty finite sets. -/
theorem finite_cover {K : Type} [Group K] (f : K → ℝ) (s : ℕ → Finset K)
    (ne : ∀ n, (s n).Nonempty) {L t : ℝ} (lt : t < L)
    (avg : ∀ v : ℕ → K, Tendsto
      (fun n => (∑ q ∈ s n, f (q * v n)) / (s n).card) atTop (𝓝 L)) :
    ∃ Q : Finset K, ∀ v, ∃ q ∈ Q, t ≤ f (q*v) := by
  by_contra! bad
  choose v hv using fun n => bad (s n)
  obtain ⟨n,hn⟩ := ((avg v).eventually (lt_mem_nhds lt)).exists
  have pos : 0 < ((s n).card:ℝ) := by exact_mod_cast card_pos.mpr (ne n)
  apply (not_le_of_gt hn)
  rw [div_le_iff₀ pos,mul_comm]
  simpa using sum_le_sum (s := s n) (fun q hq => (hv n q hq).le)

#print axioms finite_action
#print axioms finite_cover
end Graham
