import ChebBound

/- A real-variable proof of the fast decay of the test moments.
   Instead of changing variables to an angle, integrate the polynomial identity
   2 T_j = T'_(j+1)/(j+1) - T'_(j-1)/(j-1) once per step. -/
noncomputable section
open Set MeasureTheory Polynomial Polynomial.Chebyshev
namespace KLPS

variable {w : Fn}

def coeff (hw : Window w) (i : ℕ) := testPoly (D i w) (hw.smooth.cont i)

lemma coeff_deriv (hw : Window w) (i : ℕ) (p : Poly) :
    coeff hw i (derivative p) = - coeff hw (i+1) p := by
  calc
    _ = ∫ x in (-1 : ℝ)..1, D i w x * D 1 (val p) x := by
      apply intervalIntegral.integral_congr
      rw [box]
      intro x hx
      dsimp only
      rw [D_val 1 p hx]
      rfl
    _ = _ := by
      rw [hw.parts (smooth_val p) i 1, pow_one, neg_one_mul]
      rfl

lemma coeff_U (hw : Window w) (i j : ℕ) :
    (j+1 : ℝ) * coeff hw i (U ℝ j) = -coeff hw (i+1) (Tn (j+1)) := by
  rw [← coeff_deriv, Tn, T_derivative_eq_U, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [show ((↑((j : ℤ) + 1) : Poly) * U ℝ j) = (j+1 : ℝ) • U ℝ j by
    rw [smul_eq_C_mul]; simp]
  rw [map_smul, smul_eq_mul]

lemma coeff_step (hw : Window w) (i j : ℕ) :
    2 * coeff hw i (Tn (j+2)) =
      coeff hw (i+1) (Tn (j+1)) / (j+1 : ℝ) -
      coeff hw (i+1) (Tn (j+3)) / (j+3 : ℝ) := by
  have h (k : ℕ) : coeff hw i (U ℝ k) =
      -(coeff hw (i+1) (Tn (k+1)) / (k+1 : ℝ)) := by
    rw [← neg_div, eq_div_iff (by positivity), mul_comm]
    exact coeff_U hw i k
  have e : (2 : ℝ) • Tn (j+2) = U ℝ ↑(j+2 : ℕ) - U ℝ j := by
    rw [smul_eq_C_mul, Tn]
    push_cast
    exact two_mul_T_eq_U_sub_U ℝ _
  rw [← smul_eq_mul, ← map_smul, e, map_sub, h, h]
  push_cast
  ring_nf

theorem coeff_decay (hw : Window w) {s : ℕ} (hs : 0 < s) (m i j : ℕ) (hj : s+m ≤ j) :
    |coeff hw i (Tn j)| ≤ mass w (i+m) / (s : ℝ)^m := by
  induction m generalizing i j with
  | zero =>
    rw [add_zero, pow_zero, div_one]
    simpa only [mul_one] using! hw.bound (wave_cont j) i (e := 1) (fun _ hx => wave_bound j hx)
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j'+2 := ⟨j-2, by omega⟩
    have h (k : ℕ) (hk : s+m ≤ k) :
        |coeff hw (i+1) (Tn k) / (k : ℝ)| ≤ mass w (i+(m+1)) / (s : ℝ)^(m+1) := by
      rw [abs_div, Nat.abs_cast, pow_succ, ← div_div]
      have h₀ := mass_nonneg w (i+(m+1))
      have hs' : (s : ℝ) ≤ k := by exact_mod_cast (show s ≤ k by omega)
      apply div_le_div₀ (by positivity) _ (by positivity) hs'
      rw [show i+(m+1) = i+1+m by omega]
      exact ih _ _ hk
    have h₁ := h (j+1) (by omega)
    have h₂ := h (j+3) (by omega)
    push_cast at h₁ h₂
    have ht := abs_sub (coeff hw (i+1) (Tn (j+1)) / (j+1 : ℝ))
      (coeff hw (i+1) (Tn (j+3)) / (j+3 : ℝ))
    rw [← coeff_step, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    linarith


def osc (hw : Window w) (K : ℕ) : Poly →ₗ[ℝ] ℝ :=
  testPoly (fun x => w x * wave K x) ((hw.smooth 0).continuousOn.mul (wave_cont K))

lemma osc_T (hw : Window w) (K j : ℕ) (hj : j ≤ K) :
    2 * osc hw K (Tn j) = coeff hw 0 (Tn (K+j)) + coeff hw 0 (Tn (K-j)) := by
  rw [← map_add, show Tn (K+j) + Tn (K-j) = 2 * Tn K * Tn j by
    simp only [Tn, Nat.cast_add, Nat.cast_sub hj, T_mul_T]]
  change 2 * (∫ x in (-1 : ℝ)..1, w x * wave K x * wave j x) =
    ∫ x in (-1 : ℝ)..1, D 0 w x * val _ x
  rw [← intervalIntegral.integral_const_mul]
  simp only [wave, D, iteratedDerivWithin_zero, val, eval_mul, eval_ofNat]
  congr 1
  ext
  ring

lemma osc_bound (hw : Window w) {s : ℕ} (hs : 0 < s) {K m n : ℕ}
    (hK : n + (s+m) ≤ K+1) (j : ℕ) (hj : j < n) :
    |osc hw K (Tn j)| ≤ mass w m / (s : ℝ)^m := by
  have h₁ := coeff_decay hw hs m 0 (K+j) (by omega)
  have h₂ := coeff_decay hw hs m 0 (K-j) (by omega)
  have h₃ := abs_add_le (coeff hw 0 (Tn (K+j))) (coeff hw 0 (Tn (K-j)))
  rw [← osc_T hw K j (by omega), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₃
  rw [zero_add] at h₁ h₂
  linarith

structure Weight (w : Fn) : Prop extends Window w where
  nonneg : ∀ x ∈ I, 0 ≤ w x
  unit : (∫ x in (-1 : ℝ)..1, w x) = 1

lemma Weight.zero (hw : Weight w) : coeff hw.toWindow 0 (Tn 0) = 1 := by
  change (∫ x in (-1 : ℝ)..1, D 0 w x * wave 0 x) = _
  simpa [D, wave, val, Tn] using hw.unit

lemma Weight.signal (hw : Weight w) {K m s q : ℕ} (hs : 0 < s) (hK : s+m ≤ K+K)
    (ht : mass w m / (s : ℝ)^m ≤ 1/6)
    {p : Poly} {ε : ℝ} (he : 0 < ε)
    (hnear : ∀ x ∈ I, w x ≠ 0 → |D q (val p) x - ε * wave K x| ≤ ε/12) :
    scale w q * ε / 3 ≤ (scale w q • moment hw.toWindow (wave_cont K) q) p := by
  have h₀ : 5 / 12 ≤ osc hw.toWindow K (Tn K) := by
    have h := coeff_decay hw.toWindow hs m 0 (K+K) hK
    rw [zero_add] at h
    have t := osc_T hw.toWindow K K le_rfl
    rw [Nat.sub_self, hw.zero] at t
    linarith [(abs_le.mp (h.trans ht)).1]
  have hc := (hw.smooth 0).continuousOn
  have h₁ : ε * osc hw.toWindow K (Tn K) - moment hw.toWindow (wave_cont K) q p ≤ ε / 12 := by
    rw [moment_apply]
    change ε * (∫ x in (-1 : ℝ)..1, w x * wave K x * wave K x) - _ ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · calc
        _ ≤ ∫ x in (-1 : ℝ)..1, w x * (ε/12) := by
          apply intervalIntegral.integral_mono_on ends
            (intI ((continuousOn_const.mul ((hc.mul (wave_cont K)).mul (wave_cont K))).sub
              ((hc.mul (wave_cont K)).mul ((smooth_val p).cont q))))
            (intI (hc.mul continuousOn_const))
          intro x hx
          by_cases h : w x = 0
          · simp [h]
          have ha := hnear x hx h
          have hb : |-(wave K x) * (D q (val p) x - ε * wave K x)| ≤ ε/12 := by
            rw [abs_mul, abs_neg]
            exact (mul_le_of_le_one_left (abs_nonneg _) (wave_bound K hx)).trans ha
          convert mul_le_mul_of_nonneg_left (le_of_abs_le hb) (hw.nonneg _ hx) using 1
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring
        _ = _ := by rw [intervalIntegral.integral_mul_const, hw.unit, one_mul]
    · exact intI (continuousOn_const.mul ((hc.mul (wave_cont K)).mul (wave_cont K)))
    · exact intI ((hc.mul (wave_cont K)).mul ((smooth_val p).cont q))
  rw [LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos w q).le
  linarith [mul_le_mul_of_nonneg_left h₀ he.le]

end KLPS

#print axioms KLPS.coeff_decay
#print axioms KLPS.Weight.signal
