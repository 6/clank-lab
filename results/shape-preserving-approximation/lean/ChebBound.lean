import LocalMoment

/- Bounds for a linear functional on the Chebyshev basis extend to arbitrary polynomials
   bounded on I. Nonnegative Chebyshev expansions of derivatives preserve the sharp
   power n^(2q) in the derivative estimate. -/
noncomputable section
open Set MeasureTheory Polynomial Polynomial.Chebyshev Real
namespace KLPS

abbrev Tn (j : ℕ) : Poly := T ℝ j
abbrev wave (j : ℕ) : Fn := val (Tn j)

lemma wave_cont (j : ℕ) : ContinuousOn (wave j) I := (Tn j).continuous.continuousOn

lemma wave_bound (j : ℕ) {x : ℝ} (hx : x ∈ I) : |wave j x| ≤ 1 :=
  abs_eval_T_real_le_one _ (abs_le.mpr hx)

lemma cheb_expansion {n : ℕ} {p : Poly} (hp : p.natDegree < n) :
    ∃ c : ℕ → ℝ, p = ∑ i ∈ Finset.range n, c i • Tn i := by
  have hmem : p ∈ degreeLT ℝ n := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio n = Finset.range n by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, rfl⟩

lemma cheb_coefficient {n : ℕ} (c : ℕ → ℝ) {j : ℕ} (hj : j < n) :
    (∫ x, val (∑ i ∈ Finset.range n, c i • Tn i) x * wave j x ∂measureT) =
      c j * (if j = 0 then π else π/2) := by
  simp only [wave, val, eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · by_cases h : j = 0
      · rw [ite_eq_left h, h]
        exact congrArg (c 0 * ·) integral_eval_T_real_mul_self_measureT_zero
      · rw [ite_eq_right h]
        exact congrArg (c j * ·) (integral_T_real_mul_self_measureT_of_ne_zero h)
    · intro i _ hi
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hi, mul_zero]
  · exact fun i _ => integrable_measureT (by fun_prop)

lemma cheb_coeff_bound {n : ℕ} {c : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ I, |val (∑ i ∈ Finset.range n, c i • Tn i) x| ≤ b)
    {j : ℕ} (hj : j < n) : |c j| ≤ 2*b := by
  let p : Poly := ∑ i ∈ Finset.range n, c i • Tn i
  have h₁ : |∫ x, val p x * wave j x ∂measureT| ≤ b * π := by
    rw [integral_measureT_eq_integral_cos, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := b) ?_).trans
    · simp [abs_of_pos pi_pos]
    intro t _
    have ht : cos t ∈ I := ⟨neg_one_le_cos _, cos_le_one _⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound _ ht)).trans (h _ ht)
  unfold p at h₁
  rw [cheb_coefficient c hj, abs_mul] at h₁
  apply le_of_mul_le_mul_right _ pi_pos
  split at h₁
  · rw [abs_of_pos pi_pos] at h₁
    nlinarith [mul_nonneg hb pi_pos.le]
  · rw [abs_of_pos (half_pos pi_pos)] at h₁
    linarith

lemma extend_bound {n : ℕ} (L : Poly →ₗ[ℝ] ℝ) {b B : ℝ} (hb : 0 ≤ b)
    (hL : ∀ j < n, |L (Tn j)| ≤ B)
    {p : Poly} (hp : p.natDegree < n) (hm : ∀ x ∈ I, |val p x| ≤ b) :
    |L p| ≤ n * (2*b*B) := by
  obtain ⟨c, rfl⟩ := cheb_expansion hp
  rw [map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 2*b*B := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul (cheb_coeff_bound hb hm h) (hL _ h) (abs_nonneg _) (by positivity)
    _ = _ := by simp

lemma derivative_bound {n : ℕ} (L : Poly →ₗ[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ j < n, |L (Tn j)| ≤ B) (j : ℕ) (hj : j < n) :
    |L (derivative (Tn j))| ≤ (n : ℝ)^2 * B := by
  have hmem : derivative (Tn j) ∈
      Submodule.span ℕ ((fun m : ℕ => Tn m) '' Icc 0 (j - 1)) :=
    T_iterate_derivative_mem_span_T j 1
  suffices hh : |L (derivative (Tn j))| ≤ (derivative (Tn j)).eval 1 * B by
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hB)
    rw [Tn, derivative_T_eval_one]
    push_cast
    gcongr
  generalize derivative (Tn j) = p at *
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    simp only [Tn, T_eval_one, one_mul]
    exact hL m (by have := hm.2; omega)
  | zero => simp
  | add x y _ _ ih₁ ih₂ =>
    rw [map_add, eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih₁ ih₂)
  | smul a x _ ih =>
    rw [map_nsmul, eval_smul, nsmul_eq_mul, nsmul_eq_mul, abs_mul,
      Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

lemma pd_bound {n : ℕ} (L : Poly →ₗ[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ j < n, |L (Tn j)| ≤ B) (q : ℕ) (j : ℕ) (hj : j < n) :
    |L (pd q (Tn j))| ≤ (n : ℝ)^(2*q) * B := by
  induction q generalizing j with
  | zero => simpa [pd_eq] using hL _ hj
  | succ q ih =>
    have h := derivative_bound (L.comp (pd q))
      (show 0 ≤ (n : ℝ)^(2*q) * B by positivity) ih j hj
    simp only [LinearMap.comp_apply, pd_eq] at h
    rw [pd_eq, Function.iterate_succ_apply, Nat.mul_succ, pow_add, mul_comm _ ((n : ℝ)^2),
      mul_assoc]
    exact h

end KLPS

#print axioms KLPS.extend_bound
#print axioms KLPS.pd_bound
