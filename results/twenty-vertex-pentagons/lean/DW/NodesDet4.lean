import DW.NodesDet3

/-!
# The determinant of a normalized basis
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DW

section
variable {K : Type} [Field K] {a : ℕ → K} {G : Finset ℕ → Submodule K (ℕ → K × K)}

theorem NormN_det (h : Generic a) :
    ∀ (n : ℕ) (U : Finset ℕ) (f : Fin (n + 1) → ℕ → K × K), U.card = n + 1 →
      NormN a G n U f → ∀ e : Fin (n + 1) → ℕ, Function.Injective e → (∀ r, e r ∈ U) →
      ∀ φ : Fin (n + 1) → (K × K →ₗ[K] K),
        Matrix.det (Matrix.of fun r j => φ r (f j (e r))) =
          nodeLF (n + 1) (fun r => a (e r)) φ (kernR K (n + 1))
  | 0, U, f, hU, hf, e, hinj, he, φ => by
    have h1 : f 0 = oneOn U := hf.2.1
    calc Matrix.det (Matrix.of fun r j => φ r (f j (e r))) = φ 0 (f 0 (e 0)) :=
          Matrix.det_fin_one _
      _ = φ 0 (0, 1) := by rw [h1]; simp [oneOn, he 0]
      _ = _ := (nodeLF_kern_one _ _).symm
  | n + 1, U, f, hU, hf, e, hinj, he, φ => by
    set A : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of fun r j => φ r (f j (e r))
    have key : ∀ i : Fin (n + 2), (A.submatrix i.succAbove Fin.castSucc).det =
        nodeLF (n + 1) (fun r => a (e (i.succAbove r)))
          (fun r => (φ (i.succAbove r)).comp
            (mulXcL (a (e i) * a (e (i.succAbove r))) (a (e (i.succAbove r)))))
          (kernR K (n + 1)) := by
      intro i
      set b := e i with hbdef
      obtain ⟨f', hf'N, M, hM, hMd⟩ := hf.2 b (he i)
      set e' : Fin (n + 1) → ℕ := fun r => e (i.succAbove r) with he'def
      have he'ne : ∀ r, e' r ≠ b := fun r h0 => Fin.succAbove_ne i r (hinj h0)
      have he'U : ∀ r, e' r ∈ U.erase b := fun r => Finset.mem_erase.2 ⟨he'ne r, he _⟩
      have he'inj : Function.Injective e' := hinj.comp Fin.succAbove_right_injective
      have hcard : (U.erase b).card = n + 1 := by
        rw [Finset.card_erase_of_mem (he i), hU]; rfl
      set c : Fin (n + 1) → K := fun r => (dd (a b) (a (e' r)))⁻¹
      set χ : Fin (n + 1) → (K × K →ₗ[K] K) := fun r =>
        (φ (i.succAbove r)).comp (mulXcL (a b * a (e' r)) (a (e' r)))
      have IH := NormN_det h n (U.erase b) f' hcard hf'N e' he'inj he'U (fun r => c r • χ r)
      rw [nodeLF_smul] at IH
      have hL : ∀ r x, φ (i.succAbove r) (ainv (a b) (a (e' r)) x) = (c r • χ r) x := by
        intro r x
        simp only [ainv, map_smul, LinearMap.smul_apply, χ, c, LinearMap.comp_apply,
          mulXcL_apply]
      have hsub : A.submatrix i.succAbove Fin.castSucc =
          (Matrix.of fun r k => (c r • χ r) (f' k (e' r))) * M.transpose := by
        ext r j
        simp only [Matrix.submatrix_apply, A, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply]
        have h1 : f j.castSucc (e' r) = ainv (a b) (a (e' r)) (lc M f' j (e' r)) := by
          rw [← hM j]
          simp only [del, he'ne r, ↓reduceIte]
          rw [ainv_act (h.ne_zero _) (dd_ne' h (he'ne r))]
        rw [h1, hL]
        simp only [lc, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have himg : Finset.univ.image e' = U.erase b :=
        Finset.eq_of_subset_of_card_le
          (by intro x hx; obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx; exact he'U r)
          (by rw [Finset.card_image_of_injective _ he'inj, Finset.card_univ, Fintype.card_fin,
            hcard])
      have hre : ∏ s ∈ U.erase b, dd (a b) (a s) = ∏ r, dd (a b) (a (e' r)) := by
        rw [← himg, Finset.prod_image (fun x _ y _ hxy => he'inj hxy)]
      rw [hsub, Matrix.det_mul, Matrix.det_transpose, IH, hMd, hre]
      have hc : (∏ r, c r) * ∏ r, dd (a b) (a (e' r)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun r _ => inv_mul_cancel₀ (dd_ne' h (he'ne r))
      calc (∏ r, c r) * nodeLF (n + 1) (fun r => a (e' r)) χ (kernR K (n + 1)) *
            ∏ r, dd (a b) (a (e' r))
          = nodeLF (n + 1) (fun r => a (e' r)) χ (kernR K (n + 1)) *
            ((∏ r, c r) * ∏ r, dd (a b) (a (e' r))) := by ring
        _ = _ := by rw [hc, mul_one]
    rw [Matrix.det_succ_column A (Fin.last _), nodeLF_kern_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.succAbove_last, key i]
    have hl : f (Fin.last (n + 1)) = oneOn U := hf.1.2.1
    simp [A, hl, oneOn, he i, Fin.val_last]

end

end DW
