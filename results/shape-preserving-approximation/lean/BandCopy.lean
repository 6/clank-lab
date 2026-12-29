import ChebBound

/- Truncate the real Chebyshev recurrence instead of expanding a negative binomial
   series. At a node labelled (s,b) the target index is d+b+2s. Every X-factor
   consumes one unit of b. Taking the other summand consumes one unit of s. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
namespace KLPS

def copyWave (d : ℕ) : ℕ → ℕ → Poly
  | 0, b => Tn (d+b)
  | _+1, 0 => 0
  | s+1, b+1 => 2 * X * copyWave d (s+1) b - copyWave d s (b+1)
termination_by s b => s+b

lemma copy_degree (d s b : ℕ) : (copyWave d s b).natDegree ≤ d+b := by
  induction s, b using copyWave.induct with
  | case1 b => simp [copyWave, Tn, natDegree_T]; omega
  | case2 => simp [copyWave]
  | case3 s b ih₁ ih₂ =>
    rw [copyWave]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ih₂)
    refine (natDegree_mul_le).trans ?_
    have h : (2 * X : Poly).natDegree ≤ 1 := by
      exact natDegree_mul_le.trans (by simp)
    omega

lemma wave_rec (d s b : ℕ) (x : ℝ) :
    wave (d+(b+1)+2*(s+1)) x =
      2*x*wave (d+b+2*(s+1)) x - wave (d+(b+1)+2*s) x := by
  let j := d+(b+1)+2*s
  rw [show d+(b+1)+2*(s+1) = j+2 by unfold j; omega,
    show d+b+2*(s+1) = j+1 by unfold j; omega]
  simp only [wave, val, Tn, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub,
    eval_mul, eval_ofNat, eval_X]
  simp [j]

lemma copy_global (d s b : ℕ) {x : ℝ} (hx : x ∈ I) :
    |val (copyWave d s b) x| ≤ (3 : ℝ)^(s+b) := by
  induction s, b using copyWave.induct with
  | case1 b =>
    rw [copyWave]
    exact (wave_bound _ hx).trans (one_le_pow₀ (by norm_num))
  | case2 => simp [copyWave, val]
  | case3 s b ih₁ ih₂ =>
    simp only [copyWave, val, eval_sub, eval_mul, eval_ofNat, eval_X] at *
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := mul_le_mul (show 2 * |x| ≤ 2 by linarith [abs_le.mpr hx])
      ih₁ (abs_nonneg _) (by norm_num)
    rw [show s+1+b = s+(b+1) by omega] at h
    rw [show s+1+(b+1) = s+(b+1)+1 by omega, pow_succ]
    linarith

lemma copy_band (d s b : ℕ) {x : ℝ} (hx : |x| ≤ 1/8) :
    |val (copyWave d s b) x - wave (d+b+2*s) x| ≤ (2 : ℝ)^s / 2^b := by
  induction s, b using copyWave.induct with
  | case1 b => simp [copyWave, wave]
  | case2 s =>
    have hx' : x ∈ I := abs_le.mp (hx.trans (by norm_num))
    simp only [copyWave, val, eval_zero, zero_sub, abs_neg, pow_zero, div_one]
    exact (wave_bound _ hx').trans (one_le_pow₀ (by norm_num))
  | case3 s b ih₁ ih₂ =>
    rw [copyWave, wave_rec]
    have he : val (2 * X * copyWave d (s+1) b - copyWave d s (b+1)) x =
        2*x * val (copyWave d (s+1) b) x - val (copyWave d s (b+1)) x := by simp [val]
    rw [he, show ∀ u v a c : ℝ, 2*x*u-v-(2*x*a-c) = 2*x*(u-a)-(v-c) by intros; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := mul_le_mul (show 2 * |x| ≤ 1/4 by linarith) ih₁ (abs_nonneg _) (by norm_num)
    apply (add_le_add h ih₂).trans
    rw [pow_succ, pow_succ]
    exact le_of_eq (by field_simp; ring)

theorem band_polynomial (d s : ℕ) (hd : 3*s+1 ≤ d) :
    ∃ p : Poly, p.natDegree ≤ d ∧
      (∀ x ∈ I, |val p x| ≤ (3 : ℝ)^(4*s+1)) ∧
      ∀ x : ℝ, |x| ≤ 1/8 → |val p x - wave (d+2*s) x| ≤ 1 / 2^(2*s+1) := by
  let a := d - (3*s+1)
  have h : a+(3*s+1) = d := Nat.sub_add_cancel hd
  refine ⟨copyWave a s (3*s+1), (copy_degree _ _ _).trans h.le, ?_, ?_⟩
  · intro x hx
    rw [show 4*s+1 = s+(3*s+1) by omega]
    exact copy_global _ _ _ hx
  · intro x hx
    have e := copy_band a s (3*s+1) hx
    rw [h, show 3*s+1 = s+(2*s+1) by omega, pow_add] at e
    rw [← show 3*s+1 = s+(2*s+1) by omega] at e
    convert e using 1
    field_simp

end KLPS

#print axioms KLPS.band_polynomial
