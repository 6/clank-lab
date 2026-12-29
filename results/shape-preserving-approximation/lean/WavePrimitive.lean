import Primitives

/- An integration-by-parts recurrence with no boundary terms at -1.
   Each integration gains an inverse frequency even with a smooth multiplier. -/
noncomputable section
open Set MeasureTheory Polynomial Polynomial.Chebyshev
namespace KLPS

def pair (j : ℕ) (f g : Fn) : Fn :=
  (2 * (j+3 : ℝ))⁻¹ • f - (2 * (j+1 : ℝ))⁻¹ • g

lemma pair_cont (j : ℕ) {f g : Fn} (hf : Continuous f) (hg : Continuous g) :
    Continuous (pair j f g) := (hf.const_smul _).sub (hg.const_smul _)

lemma pair_prim (b j : ℕ) {f g : Fn} (hf : Continuous f) (hg : Continuous g) :
    prim b (pair j f g) = pair j (prim b f) (prim b g) := by
  rw [pair, prim_sub (hf.const_smul _) (hg.const_smul _), prim_smul, prim_smul]; rfl

lemma pair_mul (j : ℕ) (a f g : Fn) :
    a * pair j f g = pair j (a * f) (a * g) := by
  ext x
  simp only [pair, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pair_bound {n j : ℕ} (hn : 0 < n) (hj : n ≤ j+1)
    {f g : Fn} {x d : ℝ} (hf : |f x| ≤ d) (hg : |g x| ≤ d) :
    |pair j f g x| ≤ d / n := by
  have h (k : ℕ) (hk : n ≤ k) {v : ℝ} (hv : |v| ≤ d) :
      |(2*(k : ℝ))⁻¹ * v| ≤ d / (2*n) := by
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*(k : ℝ))⁻¹), inv_mul_eq_div]
    exact div_le_div₀ ((abs_nonneg _).trans hv) hv (by positivity) (by gcongr)
  have h₁ := h (j+3) (by omega) hf
  have h₂ := h (j+1) hj hg
  push_cast at h₁ h₂
  simp only [pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma wave_hasDeriv (j : ℕ) (x : ℝ) :
    HasDerivAt (wave (j+1)) ((j+1 : ℝ) * val (U ℝ j) x) x := by
  have h := (Tn (j+1)).hasDerivAt x
  rw [Tn, T_derivative_eq_U, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  simpa [wave, val, Tn] using! h

lemma wave_pair_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (pair j (wave (j+3)) (wave (j+1))) (wave (j+2) x) x := by
  have e : (2 : ℝ) • Tn (j+2) = U ℝ ↑(j+2 : ℕ) - U ℝ j := by
    rw [smul_eq_C_mul, Tn]
    push_cast
    exact two_mul_T_eq_U_sub_U ℝ _
  have v := congrArg (eval x) e
  rw [smul_eq_C_mul, eval_mul, eval_C, eval_sub] at v
  have h := ((wave_hasDeriv (j+2) x).const_mul (2 * (j+3 : ℝ))⁻¹).sub
    ((wave_hasDeriv j x).const_mul (2 * (j+1 : ℝ))⁻¹)
  convert h using 1
  · rfl
  unfold wave val
  push_cast
  rw [show (j : ℝ)+2+1 = j+3 by ring]
  push_cast at v
  field_simp
  linarith

lemma cont_wave (j : ℕ) : Continuous (wave j) := (global_val (Tn j)).continuous

lemma parts_wave {a : Fn} (ha : Global a) (h₀ : a (-1) = 0) (j : ℕ) :
    J (a * wave (j+2)) =
    pair j (a * wave (j+3)) (a * wave (j+1)) -
      J (pair j (deriv a * wave (j+3)) (deriv a * wave (j+1))) := by
  rw [← pair_mul, ← pair_mul]
  ext x
  obtain ⟨ha₁, ha₂⟩ := contDiff_infty_iff_deriv.mp ha
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1 : ℝ)) (b := x) ha.continuous.continuousOn
    (pair_cont j (cont_wave _) (cont_wave _)).continuousOn (fun t _ => (ha₁ t).hasDerivAt)
    (fun t _ => wave_pair_deriv j t) (ha₂.continuous.intervalIntegrable _ _)
    ((cont_wave _).intervalIntegrable _ _)
  rw [h₀, zero_mul, sub_zero] at h
  exact h

lemma bounded_I {a : Fn} (ha : Continuous a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ I, |a x| ≤ C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.continuousOn (s := I))
  simp only [Real.norm_eq_abs] at h
  exact ⟨C, (abs_nonneg _).trans (h (-1) ⟨le_rfl, ends⟩), h⟩

theorem prim_wave (b : ℕ) {a : Fn} (ha : Global a)
    (h₀ : ∀ i, iteratedDeriv i a (-1) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n K : ℕ, 0 < n → n+b ≤ K →
      ∀ x ∈ I, |prim b (a * wave K) x| ≤ C / (n : ℝ)^b := by
  induction b generalizing a with
  | zero =>
    obtain ⟨C,hC,h⟩ := bounded_I ha.continuous
    refine ⟨C,hC,fun n K _ _ x hx => ?_⟩
    rw [prim_zero, Pi.mul_apply, abs_mul, pow_zero, div_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound K hx)).trans (h x hx)
  | succ b ih =>
    have ha' := (contDiff_infty_iff_deriv.mp ha).2
    obtain ⟨C,hC,h⟩ := ih ha h₀
    obtain ⟨E,hE,e⟩ := ih ha' (fun i => by rw [← iteratedDeriv_succ']; exact h₀ (i+1))
    refine ⟨C+2*E,by positivity,fun n K hn hK x hx => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ K by omega)
    have hc (a : Fn) (ha : Continuous a) (k : ℕ) := ha.mul (cont_wave k)
    have hp (a : Fn) (ha : Continuous a) := pair_cont j (hc a ha (j+3)) (hc a ha (j+1))
    rw [prim_succ', parts_wave ha (by simpa using h₀ 0), prim_sub
      (hp a ha.continuous) (J_cont (hp _ ha'.continuous)),
      pair_prim _ _ (hc a ha.continuous _) (hc a ha.continuous _),
      ← prim_succ', prim_succ, pair_prim _ _ (hc _ ha'.continuous _) (hc _ ha'.continuous _),
      Pi.sub_apply]
    have aux := pair_bound (j := j) hn (by omega)
      (h n (j+3) hn (by omega) x hx) (h n (j+1) hn (by omega) x hx)
    refine (abs_sub _ _).trans ((add_le_add aux (J_bound
      (fun y hy => pair_bound (j := j) hn (by omega) (e n (j+3) hn (by omega) y hy)
        (e n (j+1) hn (by omega) y hy)) hx)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by field_simp)

end KLPS

#print axioms KLPS.prim_wave
