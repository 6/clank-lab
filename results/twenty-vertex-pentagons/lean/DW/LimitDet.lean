import DW.Defs

/-! # Node determinants divided by the Vandermonde -/

open PowerSeries Finset

namespace DW.Limit

/-- A determinant of values at the nodes `ε α_i` is `V(α) ε^N` times an integral element whose
reduction is the determinant of coefficients. -/
theorem det_nodes {k : Type} [Field k] {n : ℕ} (α : Fin n → k) (hα : Function.Injective α)
    (M : Matrix (Fin n) (Fin n) k⟦X⟧) (c e : Fin n → Fin n → k⟦X⟧)
    (h : ∀ i j, M i j = ∑ r : Fin n, (C (α i) * X) ^ (r : ℕ) * c r j + X ^ n * e i j) :
    ∃ D : k⟦X⟧, M.det = C (Matrix.vandermonde α).det * X ^ (∑ r : Fin n, (r : ℕ)) * D ∧
      constantCoeff D = Matrix.det (Matrix.of fun r j => constantCoeff (c r j)) := by
  set V : Matrix (Fin n) (Fin n) k := Matrix.vandermonde α
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]; exact Matrix.det_vandermonde_ne_zero_iff.2 hα
  let VC : Matrix (Fin n) (Fin n) k⟦X⟧ := V.map (C : k →+* k⟦X⟧)
  let WC : Matrix (Fin n) (Fin n) k⟦X⟧ := V⁻¹.map (C : k →+* k⟦X⟧)
  have hW : VC * WC = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hV]
    simp
  let E : Matrix (Fin n) (Fin n) k⟦X⟧ := Matrix.of e
  let Q : Matrix (Fin n) (Fin n) k⟦X⟧ :=
    Matrix.of fun r j => c r j + X ^ (n - (r : ℕ)) * (WC * E) r j
  have hM : M = VC * (Matrix.diagonal (fun r : Fin n => (X : k⟦X⟧) ^ (r : ℕ)) * Q) := by
    have h1 : Matrix.diagonal (fun r : Fin n => (X : k⟦X⟧) ^ (r : ℕ)) * Q =
        Matrix.of (fun r j : Fin n => X ^ (r : ℕ) * c r j) + (X ^ n : k⟦X⟧) • (WC * E) := by
      ext1 r j
      rw [Matrix.diagonal_mul]
      simp only [Q, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc (X ^ (r : ℕ)) (X ^ (n - (r : ℕ))), ← pow_add,
        Nat.add_sub_cancel' r.2.le]
    rw [h1, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    ext1 i j
    rw [h, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    simp only [VC, V, Matrix.map_apply, Matrix.vandermonde_apply, map_pow]
    ring
  refine ⟨Q.det, ?_, ?_⟩
  · rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_pow_eq_pow_sum]
    have : VC.det = C V.det := by
      rw [RingHom.map_det]; rfl
    rw [this, mul_assoc]
  · rw [RingHom.map_det]
    congr 1
    ext1 r j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Q, Matrix.of_apply, map_add, map_mul,
      map_pow, constantCoeff_X]
    rw [zero_pow (by omega)]
    simp

/-- Evaluation of a rational series at `ε α`. -/
noncomputable def ev {k : Type} [Field k] [CharZero k] (α : k) : ℚ⟦X⟧ →+* k⟦X⟧ :=
  (rescale α).comp (PowerSeries.map (algebraMap ℚ k))

theorem ev_X {k : Type} [Field k] [CharZero k] (α : k) : ev α X = C α * X := by
  simp [ev, rescale_X]

/-- Splitting off the first `n` coefficients. -/
theorem ev_split {k : Type} [Field k] [CharZero k] (α : k) (n : ℕ) (f : ℚ⟦X⟧) :
    ∃ g : k⟦X⟧, ev α f = ∑ r : Fin n, (C α * X) ^ (r : ℕ) * C (algebraMap ℚ k (coeff (r : ℕ) f)) +
      X ^ n * g := by
  have : X ^ n ∣ ev α f - ∑ r : Fin n, (C α * X) ^ (r : ℕ) * C (algebraMap ℚ k (coeff (r : ℕ) f)) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp only [ev, RingHom.comp_apply, coeff_rescale, coeff_map, mul_pow, ← map_pow]
      rw [mul_comm (C _ * X ^ m), ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
      simp [mul_comm]
    · intro b _ hb
      have : m ≠ b := fun h => hb (Fin.ext h.symm)
      rw [mul_pow, ← map_pow, mul_comm (C _ * X ^ _), ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_right this, mul_zero]
    · simp
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by rw [← hg]; ring⟩

end DW.Limit
