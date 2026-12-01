import PadicCircuits.GaleFibers

/-! Normalization and the logarithmic Jacobian of a Laurent circuit. -/

namespace LocalFewnomial

open scoped BigOperators Matrix

variable {p n : ℕ} [Fact p.Prime]

theorem phaseOne_one : PhaseOne (1 : ℚ_[p]) := by
  exact ⟨one_ne_zero, 0, 0, by simp, by simp⟩

theorem PhaseOne.mul {x y : ℚ_[p]} (hx : PhaseOne x) (hy : PhaseOne y) :
    PhaseOne (x * y) := by
  simpa [one_div, div_eq_mul_inv] using hx.div (phaseOne_one.div hy)

theorem PhaseOne.zpow {x : ℚ_[p]} (hx : PhaseOne x) (e : ℤ) :
    PhaseOne (x ^ e) := by
  have hnat (k : ℕ) : PhaseOne (x ^ k) := by
    induction k with
    | zero => simpa using (phaseOne_one (p := p))
    | succ k ih => simpa only [pow_succ] using ih.mul hx
  cases e with
  | ofNat k => simpa using hnat k
  | negSucc k => simpa [zpow_negSucc, one_div] using phaseOne_one.div (hnat (k + 1))

theorem PhaseOne.prod {ι : Type*} (s : Finset ι) (a : ι → ℚ_[p])
    (ha : ∀ i ∈ s, PhaseOne (a i)) : PhaseOne (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (phaseOne_one (p := p))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))

theorem phaseOne_monomial (a : Fin n → ℤ) {x : Fin n → ℚ_[p]}
    (hx : ∀ j, PhaseOne (x j)) : PhaseOne (monomial a x) :=
  PhaseOne.prod _ _ fun j _ ↦ (hx j).zpow (a j)

private theorem monomial_add (a b : Fin n → ℤ) {x : Fin n → ℚ_[p]}
    (hx : ∀ j, x j ≠ 0) :
    monomial (fun j ↦ a j + b j) x = monomial a x * monomial b x := by
  simp only [monomial, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem monomial_lower_mul (a : Fin n → ℤ) {x : Fin n → ℚ_[p]}
    (hx : ∀ j, x j ≠ 0) (j : Fin n) :
    monomial (fun l ↦ a l - if l = j then 1 else 0) x * x j = monomial a x := by
  have hj : monomial (fun l ↦ if l = j then 1 else 0) x = x j := by
    unfold monomial
    rw [Finset.prod_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  rw [← hj, ← monomial_add _ _ hx]
  congr 1
  funext l
  exact sub_add_cancel _ _

namespace CircuitSystem

variable (F : CircuitSystem p n)

/-- The exponent differences from the monomial with index zero. -/
def exponentDiff : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  fun k j ↦ F.exponent k.succ j - F.exponent 0 j

/-- The coefficients of the monomials with nonzero index. -/
def normalizedCoefficient : Matrix (Fin n) (Fin (n + 1)) ℚ_[p] :=
  fun i k ↦ F.coefficient i k.succ

/-- The monomial coordinates after division by the monomial with index zero. -/
noncomputable def normalizedPoint (x : Fin n → ℚ_[p]) : Fin (n + 1) → ℚ_[p] :=
  fun k ↦ monomial (F.exponentDiff k) x

/-- The exponent differences, cast into the coefficient field. -/
noncomputable def exponentDiffField : Matrix (Fin (n + 1)) (Fin n) ℚ_[p] :=
  fun k j ↦ (F.exponentDiff k j : ℚ_[p])

theorem phaseOne_normalizedPoint {x : Fin n → ℚ_[p]} (hx : ∀ j, PhaseOne (x j))
    (k : Fin (n + 1)) : PhaseOne (F.normalizedPoint x k) :=
  phaseOne_monomial _ hx

private theorem monomial_succ_factor {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0)
    (k : Fin (n + 1)) :
    monomial (F.exponent k.succ) x =
      monomial (F.exponent 0) x * F.normalizedPoint x k := by
  rw [normalizedPoint, ← monomial_add _ _ hx]
  congr 1
  funext j
  change _ = F.exponent 0 j + (F.exponent k.succ j - F.exponent 0 j)
  abel

/-- The exact factorization behind division by the monomial with index zero. -/
theorem value_factor {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0) (i : Fin n) :
    F.value x i = monomial (F.exponent 0) x *
      (F.coefficient i 0 + (F.normalizedCoefficient *ᵥ F.normalizedPoint x) i) := by
  rw [value, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
  congr 1
  · exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro k _
    rw [F.monomial_succ_factor hx]
    change _ = monomial (F.exponent 0) x * (F.coefficient i k.succ * F.normalizedPoint x k)
    ring

theorem normalized_eq_zero {x : Fin n → ℚ_[p]} (hx : ∀ j, PhaseOne (x j))
    (hroot : ∀ i, F.value x i = 0) (i : Fin n) :
    F.coefficient i 0 + (F.normalizedCoefficient *ᵥ F.normalizedPoint x) i = 0 := by
  have hfactor := F.value_factor (fun j ↦ (hx j).1) i
  rw [hroot i] at hfactor
  exact (mul_eq_zero.mp hfactor.symm).resolve_left (phaseOne_monomial _ hx).1

/-- The source Jacobian in logarithmic coordinates at a torus root. -/
theorem jacobian_mul_diagonal {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0)
    (hroot : ∀ i, F.value x i = 0) :
    F.jacobian x * Matrix.diagonal x =
      monomial (F.exponent 0) x •
        (F.normalizedCoefficient * Matrix.diagonal (F.normalizedPoint x) *
          F.exponentDiffField) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  simp only [Matrix.mul_diagonal]
  calc
    F.jacobian x i j * x j =
        ∑ k, F.coefficient i k * (F.exponent k j : ℚ_[p]) *
          monomial (F.exponent k) x := by
      rw [jacobian, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, monomial_lower_mul _ hx]
    _ = (∑ k, F.coefficient i k *
        ((F.exponent k j : ℚ_[p]) - (F.exponent 0 j : ℚ_[p])) *
          monomial (F.exponent k) x) + F.value x i * (F.exponent 0 j : ℚ_[p]) := by
      rw [value, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [hroot i, zero_mul, add_zero, Fin.sum_univ_succ, sub_self, mul_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [F.monomial_succ_factor hx]
      simp only [exponentDiffField, exponentDiff, Int.cast_sub, normalizedCoefficient]
      ring

theorem det_normalizedJacobian_ne_zero {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0)
    (hroot : ∀ i, F.value x i = 0) (hdet : (F.jacobian x).det ≠ 0) :
    (F.normalizedCoefficient * Matrix.diagonal (F.normalizedPoint x) *
      F.exponentDiffField).det ≠ 0 := by
  have h := congrArg Matrix.det (F.jacobian_mul_diagonal hx hroot)
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul] at h
  intro hz
  rw [hz, mul_zero] at h
  exact (mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j)) h

end CircuitSystem

/-- Codimension-one Cauchy–Binet, in the form needed for a common minor.
Pad with one zero row and one zero column and apply the adjugate product formula. -/
private theorem exists_common_minor {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) (B : Matrix (Fin (n + 1)) (Fin n) R)
    (hdet : (A * B).det ≠ 0) :
    ∃ k : Fin (n + 1),
      (A.submatrix id k.succAbove).det ≠ 0 ∧ (B.submatrix k.succAbove id).det ≠ 0 := by
  let A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    fun i j ↦ Fin.cases 0 (fun l ↦ A l j) i
  let B₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    fun i j ↦ Fin.cases 0 (B i) j
  have hA (k : Fin (n + 1)) :
      A₀.submatrix (0 : Fin (n + 1)).succAbove k.succAbove = A.submatrix id k.succAbove := by
    ext i j
    change A₀ i.succ (k.succAbove j) = A i (k.succAbove j)
    simp [A₀]
  have hB (k : Fin (n + 1)) :
      B₀.submatrix k.succAbove (0 : Fin (n + 1)).succAbove = B.submatrix k.succAbove id := by
    ext i j
    change B₀ (k.succAbove i) j.succ = B (k.succAbove i) j
    simp [B₀]
  have hAB :
      (A₀ * B₀).submatrix (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove =
        A * B := by
    ext i j
    change (A₀ * B₀) i.succ j.succ = (A * B) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp [A₀, B₀]
  have hsum : (∑ k, B₀.adjugate 0 k * A₀.adjugate k 0) ≠ 0 := by
    rw [← Matrix.mul_apply, ← Matrix.adjugate_mul_distrib,
      Matrix.adjugate_fin_succ_eq_det_submatrix, hAB]
    simpa using hdet
  have hterm : ∃ k, B₀.adjugate 0 k * A₀.adjugate k 0 ≠ 0 := by
    by_contra! hz
    exact hsum (Finset.sum_eq_zero fun k _ ↦ hz k)
  obtain ⟨k, hk⟩ := hterm
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.adjugate_fin_succ_eq_det_submatrix,
    hA, hB] at hk
  refine ⟨k, ?_, ?_⟩
  · intro hz
    simp [hz] at hk
  · intro hz
    simp [hz] at hk

namespace CircuitSystem

variable (F : CircuitSystem p n)

/-- A nonsingular torus root gives one index to omit in both square minors. -/
theorem exists_commonMinor_pivot {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0)
    (hroot : ∀ i, F.value x i = 0) (hdet : (F.jacobian x).det ≠ 0) :
    ∃ k : Fin (n + 1),
      (F.normalizedCoefficient.submatrix id k.succAbove).det ≠ 0 ∧
      (F.exponentDiff.submatrix k.succAbove id).det ≠ 0 := by
  obtain ⟨k, hC, hE⟩ := exists_common_minor _ _ (F.det_normalizedJacobian_ne_zero hx hroot hdet)
  have hC' :
      (F.normalizedCoefficient * Matrix.diagonal (F.normalizedPoint x)).submatrix
          id k.succAbove =
        F.normalizedCoefficient.submatrix id k.succAbove *
          Matrix.diagonal (fun j ↦ F.normalizedPoint x (k.succAbove j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, id_eq]
  rw [hC', Matrix.det_mul] at hC
  refine ⟨k, fun hz ↦ hC (by rw [hz, zero_mul]), ?_⟩
  intro hz
  have hcast := Int.cast_det (R := ℚ_[p]) (F.exponentDiff.submatrix k.succAbove id)
  rw [hz, Int.cast_zero] at hcast
  exact hE hcast.symm

/-- The same embedding selects the coefficient columns and exponent rows. -/
theorem exists_commonMinor {x : Fin n → ℚ_[p]} (hx : ∀ j, x j ≠ 0)
    (hroot : ∀ i, F.value x i = 0) (hdet : (F.jacobian x).det ≠ 0) :
    ∃ e : Fin n ↪ Fin (n + 1),
      (F.normalizedCoefficient.submatrix id e).det ≠ 0 ∧
      (F.exponentDiff.submatrix e id).det ≠ 0 := by
  obtain ⟨k, hk⟩ := F.exists_commonMinor_pivot hx hroot hdet
  exact ⟨⟨k.succAbove, Fin.succAbove_right_injective⟩, hk⟩

end CircuitSystem

end LocalFewnomial
