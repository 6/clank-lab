import DW.NodesDet4

/-!
# The determinant at distinct nodes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace DW

section
variable {K : Type} [Field K] [CharZero K]

theorem det_part {a : ℕ → K} (h : Generic a) (G : Finset ℕ → Submodule K (ℕ → K × K))
    (hG : ∀ T, GoodAt a G T) (hF1 : ∀ T : Finset ℕ, T.Nonempty → vOn a T ∉ AS G T) :
    ∀ n, 1 ≤ n → ∃ g : ℕ → ℕ → K × K,
      (∀ j, j + 1 < n → g j ∈ G (Finset.range n)) ∧ g (n - 1) = oneOn (Finset.range n) ∧
      ∀ φ : Fin n → (K × K →ₗ[K] K),
        Matrix.det (Matrix.of fun i j : Fin n => φ i (g j i)) = nodeL n a φ (kernR K n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨f, hf⟩ := NormN_exists h hG hF1 m (Finset.range (m + 1)) (by simp)
  refine ⟨fun j => if hj : j < m + 1 then f ⟨j, hj⟩ else 0, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < m + 1 := by omega
    simp only [hj', ↓reduceDIte]
    exact hf.fam.1 ⟨j, by omega⟩
  · simp only [Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceDIte]
    exact hf.fam.2.1
  · intro φ
    rw [nodeL_eq]
    have := NormN_det h m (Finset.range (m + 1)) f (by simp) hf (fun r => (r : ℕ))
      Fin.val_injective (fun r => by simp; omega) φ
    rw [← this]
    congr 1
    ext i j
    have hj : (j : ℕ) ≤ m := by omega
    simp [hj]

end

end DW
