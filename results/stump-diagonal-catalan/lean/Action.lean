import Reduction

/-! Compare the simultaneous equations with the action of every matrix.
Each image is a column of the action on the indicated generator space. -/
noncomputable section
namespace Stump
open MvPolynomial

def dual (g : Mat) : R →ₐ[ℂ] R :=
  aeval ![C (g⁻¹ 0 0) * X 0 + C (g⁻¹ 0 1) * X 1,
          C (g⁻¹ 1 0) * X 0 + C (g⁻¹ 1 1) * X 1]

def diagonal (g : Mat) : P →ₐ[ℂ] P :=
  aeval ![C (g⁻¹ 0 0) * X 0 + C (g⁻¹ 0 1) * X 1,
          C (g⁻¹ 1 0) * X 0 + C (g⁻¹ 1 1) * X 1,
          C (g 0 0) * X 2 + C (g 1 0) * X 3,
          C (g 0 1) * X 2 + C (g 1 1) * X 3]

theorem dual_mul (g h : Mat) : dual (g * h) = (dual g).comp (dual h) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [dual, Matrix.mul_inv_rev, Matrix.mul_apply, Fin.sum_univ_two,
      algebraMap_eq] <;> ring

theorem diagonal_mul (g h : Mat) :
    diagonal (g * h) = (diagonal g).comp (diagonal h) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [diagonal, Matrix.mul_inv_rev, Matrix.mul_apply, Fin.sum_univ_two,
      algebraMap_eq] <;> ring

theorem diagonal_one : diagonal 1 = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [diagonal]

theorem dual_one : dual 1 = AlgHom.id ℂ R := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [dual]

variable {z : ℂ}

theorem cube (h : Root z) : z ^ 3 = 1 := by
  unfold Root at h
  linear_combination (z - 1) * h

theorem invS (h : Root z) : (S z)⁻¹ = !![z^2, -(z^2); 0, 1] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_two, ← pow_succ', cube h]

theorem invT (h : Root z) : (T z)⁻¹ = !![1, 0; 1, z^2] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.mul_apply, Fin.sum_univ_two, ← pow_succ', cube h]

theorem actS (h : Root z) : diagonal (S z) = sAct z := by
  unfold diagonal
  rw [invS h]
  simp [S, sAct, mul_add, sub_eq_add_neg]

theorem actT (h : Root z) : diagonal (T z) = tAct z := by
  unfold diagonal
  rw [invT h]
  simp [T, tAct, sub_eq_add_neg]

theorem dualS (h : Root z) : dual (S z) = sx z := by
  simp [dual, invS h, sx, mul_add, sub_eq_add_neg]

theorem dualT (h : Root z) : dual (T z) = tx z := by
  simp [dual, invT h, tx]

theorem generators {A : Mat → Prop} (hs : A (S z)) (ht : A (T z))
    (ho : A 1) (hm : ∀ g h, A g → A h → A (g * h)) :
    ∀ g ∈ G4 z, A g := by
  intro g hg
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases (show x = S z ∨ x = T z from hx) with rfl | rfl
    · exact hs
    · exact ht
  | one => exact ho
  | mul g h _ _ ih jh => exact hm g h ih jh

theorem fixed_iff (h : Root z) (p : P) :
    (sAct z p = p ∧ tAct z p = p) ↔ ∀ g ∈ G4 z, diagonal g p = p := by
  rw [← actS h, ← actT h]
  constructor
  · rintro ⟨hs,ht⟩
    refine generators (A := fun g => diagonal g p = p) (z := z) hs ht ?_ ?_
    · rw [diagonal_one]; rfl
    · intro a b ha hb
      rw [diagonal_mul, AlgHom.comp_apply, hb, ha]
  · intro hall
    exact ⟨hall _ (Submonoid.subset_closure (by simp)),
           hall _ (Submonoid.subset_closure (by simp))⟩

theorem dual_iff (h : Root z) (p : R) :
    (sx z p = p ∧ tx z p = p) ↔ ∀ g ∈ G4 z, dual g p = p := by
  rw [← dualS h, ← dualT h]
  constructor
  · rintro ⟨hs,ht⟩
    refine generators (A := fun g => dual g p = p) (z := z) hs ht ?_ ?_
    · rw [dual_one]; rfl
    · intro a b ha hb
      rw [dual_mul, AlgHom.comp_apply, hb, ha]
  · intro hall
    exact ⟨hall _ (Submonoid.subset_closure (by simp)),
           hall _ (Submonoid.subset_closure (by simp))⟩

theorem hilbert_eq (h : Root z) :
    hilbertIdeal z = Ideal.span {p : P | (∀ g ∈ G4 z, diagonal g p = p) ∧
      constantCoeff p = 0} := by
  simp only [hilbertIdeal, positive, ← fixed_iff h, and_assoc]

def onDR (h : Root z) (g : G4 z) : DR z →ₐ[ℂ] DR z :=
  Ideal.Quotient.liftₐ _ _ (stable z (diagonal g.val)
    (fun p hp => (fixed_iff h p).mp ⟨hp.1,hp.2.1⟩ g.val g.property))

theorem detPart_iff (h : Root z) (x : DR z) :
    x ∈ detPart z ↔ ∀ g : G4 z, onDR h g x = g.val.det • x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mem_detPart]
  change (quotientMap z (sAct z p) = z • quotientMap z p ∧
          quotientMap z (tAct z p) = z • quotientMap z p) ↔
    ∀ g : G4 z, quotientMap z (diagonal g.val p) = g.val.det • quotientMap z p
  have ds : (S z).det = z := by simp [S, Matrix.det_fin_two]
  have dt : (T z).det = z := by simp [T, Matrix.det_fin_two]
  constructor
  · rintro ⟨hs, ht⟩ ⟨g,hg⟩
    change quotientMap z (diagonal g p) = g.det • quotientMap z p
    induction hg using Submonoid.closure_induction with
    | mem a ha =>
      rcases (show a = S z ∨ a = T z from ha) with rfl | rfl
      · rw [actS h, ds, hs]
      · rw [actT h, dt, ht]
    | one => simp [diagonal_one]
    | mul a b ha _ ia ib =>
      rw [diagonal_mul, AlgHom.comp_apply, Matrix.det_mul, mul_comm, mul_smul]
      change onDR h ⟨a,ha⟩ (quotientMap z (diagonal b p)) = _
      rw [ib, map_smul]
      exact congrArg (b.det • ·) ia
  · intro hall
    have hs := hall ⟨S z, Submonoid.subset_closure (by simp)⟩
    have ht := hall ⟨T z, Submonoid.subset_closure (by simp)⟩
    exact ⟨by simpa [actS h, ds] using hs, by simpa [actT h, dt] using ht⟩

#print axioms detPart_iff
#print axioms dual_iff
#print axioms hilbert_eq
end Stump
