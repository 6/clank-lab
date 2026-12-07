import Suleimanova
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped BigOperators Matrix
open Polynomial

namespace Suleimanova

/-- The characteristic polynomial of the prescribed list, including its multiplicities. -/
noncomputable def spectrumPolynomial {m : ℕ} (b : Fin m → ℝ) : Polynomial ℝ :=
  (X - C 1) * ∏ k, (X - C (-b k))

/-- The centered Gram resolution is a real orthogonal diagonalization, so its
characteristic polynomial includes one factor for each prescribed value. -/
theorem Realizes.charpoly {m : ℕ} {b : Fin m → ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : Realizes b A) :
    A.charpoly = spectrumPolynomial b := by
  classical
  obtain ⟨_, _, _, _, U, hU, hentry⟩ := hA
  let c : ℝ := (Real.sqrt ((m : ℝ) + 1))⁻¹
  have hc : c * c = 1 / ((m : ℝ) + 1) := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Fin.cases (fun _ => c) U
  let d : Fin (m + 1) → ℝ := Fin.cases 1 (fun k => -b k)
  have hQ : Q * Q.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [Q, hc]
        field_simp
      · simp [Q, ← Finset.mul_sum, hU.centered, Ne.symm (Fin.succ_ne_zero l)]
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [Q, ← Finset.sum_mul, hU.centered]
      · simpa [Q] using hU.orthonormal k l
  have hAeq : A = Q.transpose * (Matrix.diagonal d * Q) := by
    ext i j
    rw [hentry, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    simp only [Q, d, Fin.cases_zero, Fin.cases_succ, one_mul, ← hc, weightedGram]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hAeq, Matrix.charpoly_mul_comm, mul_assoc, hQ, mul_one, Matrix.charpoly_diagonal]
  rw [Fin.prod_univ_succ]
  rfl

private theorem unit_eigenvector_of_eval_charpoly_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {μ : ℝ} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = μ • v := by
  rw [Matrix.eval_charpoly] at hμ
  obtain ⟨u, hu, heig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hAu : A *ᵥ u = μ • u := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at heig
    simpa [Matrix.scalar_apply, Matrix.mulVec_diagonal] using heig.symm
  have hp : 0 < u ⬝ᵥ u := by
    apply lt_of_le_of_ne _ (Ne.symm (dotProduct_self_eq_zero.not.mpr hu))
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  let c := (Real.sqrt (u ⬝ᵥ u))⁻¹
  refine ⟨c • u, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hc : c * c = (u ⬝ᵥ u)⁻¹ := by
      dsimp [c]
      rw [← mul_inv, Real.mul_self_sqrt hp.le]
    rw [hc, inv_mul_cancel₀ hp.ne']
  · rw [Matrix.mulVec_smul, hAu, smul_comm]

/-- A Householder reflection carrying the first coordinate vector to a prescribed unit vector. -/
private theorem orthogonal_with_first_column {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : v ⬝ᵥ v = 1) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Hᵀ = H ∧ H * H = 1 ∧ H.col 0 = v := by
  classical
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  by_cases he : v = e
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [he, ← Matrix.mulVec_single_one, Matrix.one_mulVec]
  let w := e - v
  have hw : w ⬝ᵥ w ≠ 0 := dotProduct_self_eq_zero.not.mpr
    (sub_ne_zero.mpr (Ne.symm he))
  have hwe : w ⬝ᵥ w = 2 * (w ⬝ᵥ e) := by
    simp only [w, sub_dotProduct, dotProduct_sub, e, single_dotProduct, dotProduct_single,
      Pi.sub_apply, Pi.single_eq_same, one_mul, mul_one, hv]
    ring
  let t := 2 / (w ⬝ᵥ w)
  let W := Matrix.vecMulVec w w
  let H := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - t • W
  have hW : W * W = (w ⬝ᵥ w) • W := by
    simp only [W, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have ht : t * (w ⬝ᵥ w) = 2 := div_mul_cancel₀ 2 hw
  refine ⟨H, ?_, ?_, ?_⟩
  · simp [H, W, Matrix.transpose_vecMulVec]
  · simp only [H, sub_mul, mul_sub, one_mul, mul_one]
    rw [Matrix.smul_mul, Matrix.mul_smul, hW, smul_smul, smul_smul, mul_assoc t t (w ⬝ᵥ w),
      ht, mul_two, add_smul]
    abel
  · rw [← Matrix.mulVec_single_one]
    change H *ᵥ e = v
    have ht' : t * (w ⬝ᵥ e) = 1 := by
      rw [hwe] at ht
      linarith
    change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      t • Matrix.vecMulVec w w) *ᵥ e = v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    change e - t • ((w ⬝ᵥ e) • w) = v
    rw [smul_smul, ht', one_smul]
    exact sub_sub_cancel e v

private def frontEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    intro x
    cases x with
    | inl i => exact congrArg Sum.inl (Subsingleton.elim (0 : Fin 1) i)
    | inr i => rfl
  right_inv := by
    intro x
    exact Fin.cases rfl (fun _ => rfl) x

/-- Split off a specified unit eigenvector before diagonalizing its orthogonal complement. -/
private theorem diagonalize_with_first {n : ℕ}
    (tail : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), B.IsSymm →
      B.charpoly = (∏ i, (X - C (d i))) →
      ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = 1 ∧ B = V * Matrix.diagonal d * Vᵀ)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    {v : Fin (n + 1) → ℝ} (hv : v ⬝ᵥ v = 1)
    {μ : ℝ} (hev : A *ᵥ v = μ • v) {d : Fin n → ℝ}
    (hχ : A.charpoly = (X - C μ) * ∏ i, (X - C (d i))) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Qᵀ * Q = 1 ∧ Q.col 0 = v ∧ A = Q * Matrix.diagonal (Fin.cases μ d) * Qᵀ := by
  classical
  obtain ⟨H, hHt, hHH, hHcol⟩ := orthogonal_with_first_column v hv
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := frontEquiv n
  let r := Matrix.reindexAlgEquiv ℝ ℝ e
  let G := H * A * H
  let F := r.symm G
  let B := F.toBlocks₂₂
  have hGsym : G.IsSymm := by
    show Gᵀ = G
    simp only [G, Matrix.transpose_mul, hHt, hA.eq, mul_assoc]
  have hHv : H *ᵥ v = Pi.single 0 1 := by
    rw [← hHcol, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
  have hGeig : G *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
    simp only [G, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one H, hHcol,
      hev, Matrix.mulVec_smul, hHv]
  have hGentry (i : Fin (n + 1)) : G i 0 = if i = 0 then μ else 0 := by
    have hi := congrFun hGeig i
    rw [Matrix.mulVec_single_one] at hi
    simpa [Matrix.col, Pi.smul_apply, Pi.single_apply, mul_ite, eq_comm] using hi
  have hF : F = Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => μ)) 0 0 B := by
    ext (i | i) (j | j)
    · change G 0 0 = (Matrix.diagonal (fun _ : Fin 1 => μ)) i j
      rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq, hGentry]
      simp
    · change G 0 j.succ = 0
      rw [hGsym.apply j.succ 0, hGentry]
      simp
    · change G i.succ 0 = 0
      rw [hGentry]
      simp
    · rfl
  have hBsym : B.IsSymm :=
    (hGsym.reindex e.symm).submatrix Sum.inr
  have hFχ : F.charpoly = A.charpoly := by
    change (Matrix.reindex e.symm e.symm G).charpoly = A.charpoly
    rw [Matrix.charpoly_reindex]
    change (H * A * H).charpoly = A.charpoly
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, hHH, one_mul]
  have hB : B.charpoly = ∏ i, (X - C (d i)) := by
    have h := hFχ
    rw [hF, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fin.prod_univ_one, hχ] at h
    exact mul_left_cancel₀ (X_sub_C_ne_zero μ) h
  obtain ⟨V, hV, hBV⟩ := tail B d hBsym hB
  let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 V
  let K := r L
  have hL : Lᵀ * L = 1 := by
    simp [L, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hV, Matrix.fromBlocks_one]
  have hK : Kᵀ * K = 1 := by
    change r Lᵀ * r L = 1
    rw [← map_mul, hL, map_one]
  have hKcol : K.col 0 = Pi.single 0 1 := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (Pi.single 0 1 : Fin (n + 1) → ℝ) 0
      simp
    · change (0 : ℝ) = (Pi.single 0 1 : Fin (n + 1) → ℝ) k.succ
      simp [Fin.succ_ne_zero k]
  let D : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => μ)) 0 0 (Matrix.diagonal d)
  have hD : r D = Matrix.diagonal (Fin.cases μ d) := by
    change (Matrix.reindex e e) D = _
    dsimp only [D]
    rw [Matrix.fromBlocks_diagonal, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hFdec : F = L * D * Lᵀ := by
    rw [hF]
    simp only [L, D, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      one_mul, mul_one, hBV]
  have hGdec : G = K * Matrix.diagonal (Fin.cases μ d) * Kᵀ := by
    calc
      G = r F := (r.apply_symm_apply G).symm
      _ = r (L * D * Lᵀ) := congrArg r hFdec
      _ = K * Matrix.diagonal (Fin.cases μ d) * Kᵀ := by
        rw [map_mul, map_mul, hD]
        rfl
  refine ⟨H * K, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hHt, mul_assoc Kᵀ H, ← mul_assoc H H, hHH, one_mul, hK]
  · rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      hKcol, Matrix.mulVec_single_one, hHcol]
  · calc
      A = H * G * Hᵀ := by
        simp only [G, hHt, ← mul_assoc, hHH, one_mul]
        rw [mul_assoc, hHH, mul_one]
      _ = (H * K) * Matrix.diagonal (Fin.cases μ d) * (H * K)ᵀ := by
        rw [hGdec, Matrix.transpose_mul]
        simp only [mul_assoc]

private theorem diagonalize_of_charpoly (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hA : A.IsSymm) (hχ : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = 1 ∧ A = V * Matrix.diagonal d * Vᵀ := by
  induction n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    ext i
    exact i.elim0
  | succ n ih =>
    rw [Fin.prod_univ_succ] at hχ
    have hz : A.charpoly.eval (d 0) = 0 := by rw [hχ]; simp
    obtain ⟨v, hv, hev⟩ := unit_eigenvector_of_eval_charpoly_eq_zero A hz
    obtain ⟨V, hV, _, hAV⟩ := diagonalize_with_first ih hA hv hev hχ
    have hd : Fin.cases (d 0) (fun i => d i.succ) = d := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    exact ⟨V, hV, by simpa only [hd] using hAV⟩

/-- The characteristic-polynomial convention for a symmetric doubly stochastic realization. -/
def HasStochasticSpectrum {m : ℕ} (b : Fin m → ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧
  (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧ A.charpoly = spectrumPolynomial b

/-- A prescribed constant eigenvector can be used even when its eigenvalue occurs repeatedly. -/
theorem realizes_iff_hasStochasticSpectrum {m : ℕ} (b : Fin m → ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Realizes b A ↔ HasStochasticSpectrum b A := by
  classical
  constructor
  · intro hA
    exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.charpoly⟩
  · rintro ⟨hsym, hnonneg, hrow, hcol, hχ⟩
    let c : ℝ := (Real.sqrt ((m : ℝ) + 1))⁻¹
    have hc : c * c = 1 / ((m : ℝ) + 1) := by
      dsimp [c]
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    have hcne : c ≠ 0 := by dsimp [c]; positivity
    let v : Fin (m + 1) → ℝ := fun _ => c
    have hv : v ⬝ᵥ v = 1 := by
      simp [dotProduct, v, hc]
      field_simp
    have hev : A *ᵥ v = (1 : ℝ) • v := by
      ext i
      simp [Matrix.mulVec, dotProduct, v, ← Finset.sum_mul, hrow]
    have hAsymm : A.IsSymm := Matrix.IsSymm.ext fun i j => hsym j i
    obtain ⟨Q, hQ, hQcol, hAQ⟩ :=
      diagonalize_with_first (diagonalize_of_charpoly m) hAsymm hv hev hχ
    have hQ0 (i : Fin (m + 1)) : Q i 0 = c := congrFun hQcol i
    let U : Fin m → Fin (m + 1) → ℝ := fun k i => Q i k.succ
    have hQdot (i j : Fin (m + 1)) :
        ∑ k, Q k i * Q k j = if i = j then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hQ i) j
    refine ⟨hsym, hnonneg, hrow, hcol, U, ⟨?_, ?_⟩, ?_⟩
    · intro k
      have hk : c * ∑ i, U k i = 0 := by
        simpa [hQ0, U, ← Finset.mul_sum, Ne.symm (Fin.succ_ne_zero k)] using hQdot 0 k.succ
      exact (mul_eq_zero.mp hk).resolve_left hcne
    · intro k l
      simpa [U] using hQdot k.succ l.succ
    · intro i j
      rw [hAQ, mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ,
        hQ0, one_mul, hc, weightedGram, U]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- The original all-orders theorem with the spectrum stated as a characteristic polynomial. -/
def SpectralClaim : Prop :=
  (∀ (m : ℕ) (b : Fin m → ℝ), (∀ k, 0 ≤ b k) →
    ∑ k, b k ≤ weightLimit m → ∃ A, HasStochasticSpectrum b A) ∧
  (∀ (m : ℕ), Odd (m + 2) → ∀ δ : ℝ, 0 ≤ δ → δ < 1 / ((m : ℝ) + 2) →
    ¬ ∃ A, HasStochasticSpectrum (spike m δ) A)

theorem claim_iff_spectralClaim : Claim ↔ SpectralClaim := by
  simp only [Claim, SpectralClaim, realizes_iff_hasStochasticSpectrum]

#print axioms Realizes.charpoly
#print axioms realizes_iff_hasStochasticSpectrum
#print axioms claim_iff_spectralClaim

end Suleimanova
