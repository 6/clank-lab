import CyclicResultants.Chart

open Polynomial
namespace SZ

/-- Re-expand the same monic polynomial at any distinct nodes, including rival nodes. -/
theorem interp {K : Type} [Field K] {g : ℕ} (a w c : Fin g → K)
    (hc : Function.Injective c) (x : K) :
    V a w x = H c x + ∑ i, V a w (c i) *
      ∏ j ∈ Finset.univ.erase i, ((x - c j) / (c i - c j)) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [V, H]
  let N (b : Fin g → K) := Lagrange.nodal Finset.univ b
  let F := N a + ∑ i, C (w i) * chartLPoly a i
  have hn (b : Fin g → K) : IsMonicOfDegree (N b) g :=
    ⟨by simp [N, Lagrange.natDegree_nodal], Lagrange.nodal_monic⟩
  have hf : IsMonicOfDegree F g := by
    apply (hn a).add_right
    apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := g - 1) ?_) (by omega)
    intro i _
    exact (natDegree_C_mul_le _ _).trans (chartLPoly_degree a i)
  have ev (y : K) : F.eval y = V a w y := by
    simp only [F, N, eval_add, Lagrange.eval_nodal, eval_finsetSum, eval_mul, eval_C,
      chartLPoly_eval, H, V]
  have he : F - N c = Lagrange.interpolate Finset.univ c (fun i => V a w (c i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hc.injOn
    · rw [Finset.card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        (hf.natDegree_sub_lt (Nat.ne_of_gt hg) (hn c)))
    · intro i hi
      rw [eval_sub, ev, Lagrange.eval_nodal_at_node hi, sub_zero]
  rw [← ev, sub_eq_iff_eq_add.mp he, eval_add, add_comm]
  simp only [N, Lagrange.eval_nodal, H, Lagrange.interpolate_apply, Lagrange.basis,
    Lagrange.basisDivisor, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    div_eq_mul_inv, mul_comm]
end SZ
