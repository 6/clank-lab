import Sharp

/-! Sharp trace thresholds in terms of a matrix and its characteristic polynomial. -/

open Polynomial Matrix

/-- `A` is a real symmetric entrywise nonnegative stochastic matrix with
characteristic polynomial `(X - 1) * ∏ (X + b k)`. -/
def SymDSSpec {n : ℕ} (b : Fin n → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  Aᵀ = A ∧ (∀ i j, 0 ≤ A i j) ∧ A *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    A.charpoly = (X - C 1) * ∏ k, (X + C (b k))

/-- Order `n + 1`; the trace of the list is `1 - ∑ b`. -/
theorem realization_at_threshold (n : ℕ) (b : Fin n → ℝ) (hb : ∀ k, 0 ≤ b k)
    (htr : (if Even (n + 1) then (0 : ℝ) else 1 / ((n : ℝ) + 1)) ≤ 1 - ∑ k, b k) :
    ∃ A, SymDSSpec b A := by
  have hlim : ∑ k, b k ≤ Suleimanova.weightLimit n := by
    unfold Suleimanova.weightLimit
    split_ifs at htr ⊢ with h
    · linarith
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by field_simp; ring
      linarith
  obtain ⟨A, hsym, hnn, hrow, -, hχ⟩ := Suleimanova.sharp_stochastic_spectrum.1 n b hb hlim
  refine ⟨A, ?_, hnn, ?_, ?_⟩
  · ext i j; exact hsym j i
  · ext i; simpa [mulVec, dotProduct] using hrow i
  · rw [hχ, Suleimanova.spectrumPolynomial]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    simp [sub_eq_add_neg]

/-- Odd order `m + 2 ≥ 3`, any trace `t ∈ [0, 1/(m+2))`: some list of trace `t` fails. -/
theorem failure_below_odd_threshold (m : ℕ) (hodd : Odd (m + 2)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < 1 / ((m : ℝ) + 2)) :
    ∃ b : Fin (m + 1) → ℝ, (∀ k, 0 ≤ b k) ∧ 1 - ∑ k, b k = t ∧ ¬ ∃ A, SymDSSpec b A := by
  refine ⟨Suleimanova.spike m t, ?_, ?_, ?_⟩
  · intro k
    unfold Suleimanova.spike
    split_ifs
    · have : t < 1 := lt_of_lt_of_le ht (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      linarith
    · exact le_refl 0
  · simp [Suleimanova.spike, Finset.sum_ite_eq']
  · rintro ⟨A, hT, hnn, hrow, hχ⟩
    apply Suleimanova.sharp_stochastic_spectrum.2 m hodd t ht0 ht
    have hsym : ∀ i j, A i j = A j i := fun i j => by
      simpa using congrFun (congrFun hT j) i
    have hr : ∀ i, ∑ j, A i j = 1 := fun i => by
      simpa [mulVec, dotProduct] using congrFun hrow i
    refine ⟨A, hsym, hnn, hr, fun j => ?_, ?_⟩
    · rw [← hr j]; exact Finset.sum_congr rfl fun i _ => hsym i j
    · rw [hχ, Suleimanova.spectrumPolynomial]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      simp [sub_eq_add_neg]

/-- The order-five endpoint with two negative eigenvalues and two zero eigenvalues. -/
example : ∃ A, SymDSSpec (![1 / 2, 3 / 10, 0, 0] : Fin 4 → ℝ) A := by
  apply realization_at_threshold
  · intro k
    fin_cases k <;> norm_num
  · have hodd : ¬ Even (4 + 1 : ℕ) := by decide
    norm_num [hodd, Fin.sum_univ_succ]

/-- info: 'realization_at_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realization_at_threshold
/-- info: 'failure_below_odd_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failure_below_odd_threshold

/-- info: 'Suleimanova.sharp_stochastic_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Suleimanova.sharp_stochastic_spectrum
