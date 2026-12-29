import BandCopy

/- Uniform control of derivatives on the full interval and on the central band. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
namespace KLPS

lemma global_derivative {p : Poly} {n : ℕ} (hp : p.natDegree < n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ y ∈ I, |val p y| ≤ b) (r : ℕ)
    {x : ℝ} (hx : x ∈ I) :
    |val (pd r p) x| ≤ (n : ℝ) * (2*b*((n : ℝ)^(2*r))) := by
  have h₁ := pd_bound (leval x) (show (0 : ℝ) ≤ 1 by norm_num)
    (n := n) (fun j _ => wave_bound j hx) r
  simpa only [mul_one] using! extend_bound ((leval x).comp (pd r)) hb h₁ hp h

lemma pd_rescale (p : Poly) (a : ℝ) (r : ℕ) :
    pd r (p.comp (C a * X)) = C (a^r) * (pd r p).comp (C a * X) := by
  simp only [pd_eq]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      Function.iterate_succ_apply', pow_succ, map_mul Polynomial.C]
    simp [mul_assoc]

lemma band_derivative {p : Poly} {n : ℕ} (hp : p.natDegree < n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ y : ℝ, |y| ≤ 1/8 → |val p y| ≤ b) (r : ℕ)
    {x : ℝ} (hx : |x| ≤ 1/8) :
    |val (pd r p) x| ≤ 8^r * ((n : ℝ) * (2*b*((n : ℝ)^(2*r)))) := by
  have hdeg : (p.comp (C (1/8) * X)).natDegree < n := by
    rw [natDegree_comp]
    apply lt_of_le_of_lt _ hp
    exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)
  have hm : ∀ y ∈ I, |val (p.comp (C (1/8) * X)) y| ≤ b := by
    intro y hy
    simp only [val, eval_comp, eval_mul, eval_C, eval_X]
    apply h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/8)]
    linarith [abs_le.mpr hy]
  have hx' : 8*x ∈ I := by
    apply abs_le.mp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have ha := global_derivative hdeg hb hm r hx'
  rw [pd_rescale, val, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    show (1:ℝ)/8 * (8*x) = x by ring, abs_mul, abs_of_pos (by positivity : 0 < ((1:ℝ)/8)^r),
    one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at ha
  exact ha

/-- Constants for the interior derivative estimate, obtained from the Chebyshev
    differential equation. They need not be sharp. -/
def waveConst : ℕ → ℝ
  | 0 => 1
  | 1 => 4
  | j+2 => 2 * ((2*j+1 : ℝ)*waveConst (j+1) + (1+(j : ℝ)^2)*waveConst j)

lemma waveConst_pos (r : ℕ) : 0 < waveConst r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [waveConst]
  | one => norm_num [waveConst]
  | more j h₀ h₁ => rw [waveConst]; positivity

lemma wave_deriv {K : ℕ} (hK : 1 ≤ K) (r : ℕ) {x : ℝ} (hx : |x| ≤ 1/8) :
    |val (pd r (Tn K)) x| ≤ waveConst r * (K : ℝ)^r := by
  have hx₁ := hx.trans (by norm_num : (1 : ℝ)/8 ≤ 1)
  have hx₂ : 1/2 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hx₃ : 0 < 1-x^2 := by linarith
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  simp only [val, Tn, pd_eq]
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [waveConst, pow_zero, one_mul]
    exact abs_eval_T_real_le_one _ hx₁
  | one =>
    have h := congrArg (eval x) (one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℝ) ((K : ℤ)-1))
    simp only [sub_add_cancel, eval_mul, eval_sub, eval_pow, eval_intCast, eval_add,
      eval_one, eval_X] at h
    push_cast at h
    have ht := abs_sub ((T ℝ ((K : ℤ)-1)).eval x) (x * (T ℝ K).eval x)
    rw [abs_mul] at ht
    have hu := (mul_le_of_le_one_right (abs_nonneg x)
      (abs_eval_T_real_le_one K hx₁)).trans hx₁
    have hv := abs_eval_T_real_le_one ((K : ℤ)-1) hx₁
    have h' := congrArg abs h
    rw [abs_mul, abs_of_pos hx₃, abs_mul, sub_add_cancel, Nat.abs_cast] at h'
    rw [Function.iterate_one, waveConst, pow_one]
    nlinarith [mul_le_mul_of_nonneg_left (ht.trans (add_le_add hv hu)) (Nat.cast_nonneg (α := ℝ) K),
      mul_le_mul_of_nonneg_right hx₂ (abs_nonneg (eval x (derivative (T ℝ K))))]
  | more j h₀ h₁ =>
    have h := one_sub_X_sq_mul_iterate_derivative_T_eval (K : ℤ) j x
    push_cast at h
    have h₂ : |(K : ℝ)^2 - (j : ℝ)^2| ≤ (1+(j : ℝ)^2)*(K : ℝ)^2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hK₁ (n := 2)) (sq_nonneg (j : ℝ))]
    have h₃ : |(2*j+1 : ℝ)*x| ≤ (2*j+1 : ℝ)*K := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2*j+1 : ℝ))]
      exact mul_le_mul_of_nonneg_left (hx₁.trans hK₁) (by positivity)
    have hb := add_le_add (mul_le_mul h₃ h₁ (abs_nonneg _) (by positivity))
      (mul_le_mul h₂ h₀ (abs_nonneg _) (by positivity))
    rw [← abs_mul, ← abs_mul] at hb
    have ha := (abs_sub _ _).trans hb
    rw [← h, abs_mul, abs_of_pos hx₃] at ha
    have hc := (mul_le_mul_of_nonneg_right hx₂ (abs_nonneg _)).trans ha
    rw [waveConst, pow_succ _ (j+1), pow_succ _ j]
    rw [pow_succ _ j] at hc
    linarith only [hc]

end KLPS

#print axioms KLPS.band_derivative
#print axioms KLPS.wave_deriv
