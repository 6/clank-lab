import Challenge
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Width
open Polynomial Module Module.End

private lemma filter_length {n : ℕ} (q : Fin n → Bool) :
    ((List.finRange n).filter q).length = (Finset.univ.filter (fun j => q j = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext j
  simp

theorem blocks_from {n k d : ℕ} (A : Challenge.MatrixN n) (p : Polynomial ℂ) (hm : p.Monic)
    (hs : p.Separable) (hk : p.natDegree = k) (hd : 0 < d) (hn : n = k * d)
    (ha : Polynomial.aeval A p = 0) (hc : A.charpoly = p ^ d) :
    Blocks (Matrix.of.symm A) k := by
  classical
  -- the roots of p, enumerated by Fin k
  have hp0 : p ≠ 0 := hm.ne_zero
  have hnodup : p.roots.Nodup := nodup_roots hs
  have hcard : p.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hk]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  let ev : Fin k ≃ p.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  let v : Fin k → ℂ := fun i => (ev i : ℂ)
  have hvinj : Function.Injective v := fun i j h => ev.injective (Subtype.ext h)
  have hvroot : ∀ i, p.IsRoot (v i) := fun i => by
    have := (ev i).2
    rw [Multiset.mem_toFinset, mem_roots hp0] at this
    exact this
  have hvsurj : ∀ μ, p.IsRoot μ → ∃ i, v i = μ := fun μ hμ => by
    have hmem : μ ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hp0]; exact hμ
    exact ⟨ev.symm ⟨μ, hmem⟩, by simp [v]⟩
  -- the endomorphism
  let f : End ℂ (Fin n → ℂ) := Matrix.toLin' A
  have hfa : aeval f p = 0 := by
    have : aeval f p = Matrix.toLinAlgEquiv' (aeval A p) :=
      aeval_algHom_apply (Matrix.toLinAlgEquiv' : Challenge.MatrixN n ≃ₐ[ℂ] _) A p
    rw [this, ha, map_zero]
  have hss : f.IsFinitelySemisimple :=
    (isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree hfa).isFinitelySemisimple
  have hfc : f.charpoly = p ^ d := by
    rw [show f = Matrix.toLin' A from rfl, Matrix.charpoly_toLin', hc]
  -- eigenspace dimensions
  have hdim : ∀ i, finrank ℂ (f.eigenspace (v i)) = d := fun i => by
    rw [← hss.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq, hfc,
      ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    have h1 : rootMultiplicity (v i) p = 1 :=
      le_antisymm (rootMultiplicity_le_one_of_separable hs _)
        ((rootMultiplicity_pos hp0).mpr (hvroot i))
    rw [h1, mul_one]
  -- the eigenspaces of the roots span
  let E : Fin k → Submodule ℂ (Fin n → ℂ) := fun i => f.eigenspace (v i)
  have htop : (⨆ i, E i) = ⊤ := by
    have h := iSup_maxGenEigenspace_eq_top f
    simp only [hss.maxGenEigenspace_eq_eigenspace] at h
    rw [eq_top_iff, ← h]
    refine iSup_le fun μ => ?_
    by_cases hμ : f.eigenspace μ = ⊥
    · rw [hμ]; exact bot_le
    · obtain ⟨x, hx⟩ := (hasEigenvalue_iff.mpr hμ).exists_hasEigenvector
      have hr : p.IsRoot μ := by
        have h2 := aeval_apply_of_hasEigenvector (p := p) hx
        rw [hfa, LinearMap.zero_apply] at h2
        exact (smul_eq_zero.mp h2.symm).resolve_right hx.2
      obtain ⟨i, rfl⟩ := hvsurj μ hr
      exact le_iSup E i
  have hint : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E).mpr
      ⟨(eigenspaces_iSupIndep f).comp hvinj, htop⟩
  let bE : ∀ i, Basis (Fin d) ℂ (E i) := fun i => Module.finBasisOfFinrankEq ℂ (E i) (hdim i)
  let e : (Σ _ : Fin k, Fin d) ≃ Fin n :=
    (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr hn.symm))
  let B : Basis (Fin n) ℂ (Fin n → ℂ) := (hint.collectedBasis bE).reindex e
  let b : Fin n → Fin k := fun j => (e.symm j).1
  have hBmem : ∀ j, B j ∈ E (b j) := fun j => by
    simp only [B, Basis.reindex_apply]
    exact hint.collectedBasis_mem bE _
  have hD : LinearMap.toMatrix B B f = Matrix.diagonal (fun j => v (b j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hfj : f (B j) = v (b j) • B j := mem_eigenspace_iff.mp (hBmem j)
    rw [hfj, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let P := (Pi.basisFun ℂ (Fin n)).toMatrix B
  let Q := B.toMatrix (Pi.basisFun ℂ (Fin n))
  have hPQ : P * Q = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hQP : Q * P = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hPDQ : P * Matrix.diagonal (fun j => v (b j)) * Q = A := by
    rw [← hD, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have hsc : (scalar 1 : Mat ℂ n) = Matrix.of.symm (1 : Challenge.MatrixN n) := by
    funext i j
    by_cases h : i = j <;> simp [scalar, diag, h]
  have hdg : diag (fun j => v (b j)) = Matrix.of.symm (Matrix.diagonal (fun j => v (b j))) := by
    funext i j
    by_cases h : i = j <;> simp [diag, h]
  refine ⟨d, v, b, hd, hn, fun i j h => hvinj h, fun i => ?_, ?_⟩
  · rw [filter_length]
    have h1 : (Finset.univ.filter fun j => (b j == i) = true) =
        ((Finset.univ : Finset (Fin d)).map ⟨Sigma.mk i, sigma_mk_injective⟩).map
          e.toEmbedding := by
      ext j
      simp only [beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, b]
      constructor
      · intro h
        refine ⟨e.symm j, ⟨(e.symm j).2, ?_⟩, e.apply_symm_apply j⟩
        rw [← h]
      · rintro ⟨a, ⟨a1, rfl⟩, rfl⟩
        simp
    rw [h1, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · refine ⟨Matrix.of.symm P, Matrix.of.symm Q, ?_, ?_, ?_⟩
    · rw [prod_eq_mul, hsc]; simp [hPQ]
    · rw [prod_eq_mul, hsc]; simp [hQP]
    · rw [prod_eq_mul, prod_eq_mul, hdg]; simp [hPDQ]

/-- info: 'Width.blocks_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocks_from

end Width
