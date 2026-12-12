import HuovaSaarelaCounting.Density

namespace HuovaSaarela

open Filter
open scoped BigOperators Topology Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A real transition matrix with uniform stationary distribution. -/
structure DoublyStochastic (P : Matrix S S ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j, P i j = 1
  col_sum : ∀ j, ∑ i, P i j = 1

theorem doublyStochastic_one : DoublyStochastic (1 : Matrix S S ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.one_apply]
    split <;> positivity
  · intro i
    simp [Matrix.one_apply]
  · intro j
    simp [Matrix.one_apply, eq_comm]

omit [DecidableEq S] in
theorem DoublyStochastic.mul {P Q : Matrix S S ℝ} (hP : DoublyStochastic P)
    (hQ : DoublyStochastic Q) : DoublyStochastic (P * Q) := by
  refine ⟨fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (hP.nonneg i k) (hQ.nonneg k j)),
    ?_, ?_⟩
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ.row_sum, mul_one, hP.row_sum]
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hP.col_sum, one_mul, hQ.col_sum]

theorem DoublyStochastic.pow {P : Matrix S S ℝ} (hP : DoublyStochastic P) (n : ℕ) :
    DoublyStochastic (P ^ n) := by
  induction n with
  | zero => simpa using (doublyStochastic_one : DoublyStochastic (1 : Matrix S S ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul hP

omit [DecidableEq S] in
theorem DoublyStochastic.sum_mulVec {P : Matrix S S ℝ} (hP : DoublyStochastic P)
    (f : S → ℝ) : ∑ i, (P *ᵥ f) i = ∑ i, f i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hP.col_sum, one_mul]

omit [DecidableEq S] in
theorem DoublyStochastic.mulVec_const {P : Matrix S S ℝ} (hP : DoublyStochastic P) (a : ℝ) :
    P *ᵥ (fun _ => a) = fun _ => a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hP.row_sum, one_mul]

omit [DecidableEq S] in
theorem abs_mulVec_le {P : Matrix S S ℝ} (hP : DoublyStochastic P)
    {f : S → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) (i : S) : |(P *ᵥ f) i| ≤ B := by
  calc
    _ ≤ ∑ j, |P i j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * B := Finset.sum_le_sum
      (fun j _ => by rw [abs_mul, abs_of_nonneg (hP.nonneg i j)]; exact
        mul_le_mul_of_nonneg_left (hf j) (hP.nonneg i j))
    _ = B := by rw [← Finset.sum_mul, hP.row_sum, one_mul]

omit [DecidableEq S] in
theorem abs_mulVec_le_of_entry_lower_bound {P : Matrix S S ℝ} (hP : DoublyStochastic P)
    {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j) {f : S → ℝ} (hzero : ∑ j, f j = 0)
    {B : ℝ} (hf : ∀ i, |f i| ≤ B) (i : S) :
    |(P *ᵥ f) i| ≤ (1 - Fintype.card S * δ) * B := by
  have hcenter : (P *ᵥ f) i = ∑ j, (P i j - δ) * f j := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  rw [hcenter]
  calc
    _ ≤ ∑ j, |(P i j - δ) * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (P i j - δ) * B := Finset.sum_le_sum
      (fun j _ => by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hδ i j))]; exact
        mul_le_mul_of_nonneg_left (hf j) (sub_nonneg.mpr (hδ i j)))
    _ = _ := by simp [← Finset.sum_mul, Finset.sum_sub_distrib, hP.row_sum]

/-- A positive transition block contracts every centered test function.
The conclusion holds at every step, including incomplete blocks. -/
theorem uniform_mixing [Nonempty S] {P : Matrix S S ℝ} (hP : DoublyStochastic P)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδpos : 0 < δ) (hδ : ∀ i j, δ ≤ (P ^ N) i j)
    (f : S → ℝ) (i : S) :
    Tendsto (fun n : ℕ => ((P ^ n) *ᵥ f) i) atTop
      (𝓝 ((∑ j, f j) / Fintype.card S)) := by
  let b : ℝ := 1 - Fintype.card S * δ
  have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb0 : 0 ≤ b := by
    have hsum : (∑ _ : S, δ) ≤ ∑ j, (P ^ N) i j :=
      Finset.sum_le_sum (fun j _ => hδ i j)
    simpa [b, (hP.pow N).row_sum, sub_nonneg] using hsum
  have hb1 : b < 1 := by have := mul_pos hc hδpos; dsimp [b]; linarith
  let a := (∑ j, f j) / Fintype.card S
  let g : S → ℝ := fun j => f j - a
  have hzg : ∑ j, g j = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a]
    field_simp
    ring
  let B := ∑ j, |g j|
  have hB (j : S) : |g j| ≤ B :=
    Finset.single_le_sum (fun k _ => abs_nonneg (g k)) (Finset.mem_univ j)
  have hblocks (m : ℕ) (j : S) : |((P ^ (N * m)) *ᵥ g) j| ≤ b ^ m * B := by
    induction m generalizing j with
    | zero => simpa using hB j
    | succ m ih =>
      have hz : ∑ k, ((P ^ (N * m)) *ᵥ g) k = 0 := ((hP.pow _).sum_mulVec _).trans hzg
      have hh := abs_mulVec_le_of_entry_lower_bound (hP.pow N) hδ hz ih j
      rwa [Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm N, ← Nat.mul_succ,
        show b * (b ^ m * B) = b ^ (m + 1) * B by ring] at hh
  have hall (n : ℕ) : |((P ^ n) *ᵥ g) i| ≤ b ^ (n / N) * B := by
    have hh := abs_mulVec_le (hP.pow (n % N)) (hblocks (n / N)) i
    rwa [Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm (n % N), Nat.div_add_mod] at hh
  have ht0 : Tendsto (fun n : ℕ => b ^ (n / N) * B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).comp
      (Nat.tendsto_div_const_atTop hN.ne')).mul_const B
  have ht : Tendsto (fun n : ℕ => ((P ^ n) *ᵥ g) i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht0.neg) ht0
      (fun n => (abs_le.mp (hall n)).1) (fun n => (abs_le.mp (hall n)).2)
  have hshift (n : ℕ) : ((P ^ n) *ᵥ f) i = ((P ^ n) *ᵥ g) i + a := by
    have he : f = g + (fun _ => a) := by funext j; simp [g]
    conv_lhs => rw [he, Matrix.mulVec_add, (hP.pow n).mulVec_const]
    rfl
  simpa only [hshift, zero_add, a] using ht.add_const a

end HuovaSaarela
