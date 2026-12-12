import CyclicResultants.Base

/-! Check inside Lean that the exceptional polynomial leaves a nonempty open. -/
noncomputable section
open Polynomial
namespace SZ

lemma realizes {K : Type} [Field K] {g : ℕ} (c : Fin g → K) :
    ∃ f : K[X], Pal g f ∧ coeffs g f = c := by
  let b (k : ℕ) := if hk : 0 < k ∧ k ≤ g then c ⟨k - 1, by omega⟩ else 1
  let r (j : ℕ) := b (min j (2 * g - j))
  let f := ∑ j ∈ Finset.range (2 * g + 1), monomial j (r j)
  have cf (j : ℕ) (hj : j ≤ 2 * g) : f.coeff j = r j := by
    simp [f, coeff_monomial, Finset.mem_range, Nat.lt_succ_of_le hj]
  have hm : f.coeff (2 * g) = 1 := by rw [cf _ le_rfl]; simp [r, b]
  have hd : f.natDegree ≤ 2 * g :=
    natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨f, ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hm,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by simp [hm]), ?_⟩, ?_⟩
  · intro j hj
    rw [cf j hj, cf _ (Nat.sub_le ..)]
    simp only [r, Nat.sub_sub_self hj, min_comm]
  · funext i
    rw [coeffs, cf _ (by omega)]
    unfold r
    rw [min_eq_left (show i.val + 1 ≤ 2 * g - (i.val + 1) by omega)]
    simp [b, i.isLt]

lemma nonempty_open {K : Type} [Field K] [Infinite K] {g : ℕ}
    {D : MvPolynomial (Fin g) K} (h : D ≠ 0) :
    ∃ f : K[X], Pal g f ∧ MvPolynomial.eval (coeffs g f) D ≠ 0 := by
  by_contra! h0
  apply h
  apply MvPolynomial.funext
  intro c
  obtain ⟨f, hf, rfl⟩ := realizes c
  rw [map_zero, h0 f hf]

end SZ
