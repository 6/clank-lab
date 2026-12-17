import Wave

namespace KPR
noncomputable section

/-- A point with nonnegative real part is close to its modulus on the real axis. -/
private theorem norm_radial_sub (z : ℂ) (hre : 0 ≤ z.re) :
    ‖(‖z‖ : ℂ) - z‖ ≤ 2 * |z.im| := by
  have hlo := Complex.re_le_norm z
  have hhi := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hre] at hhi
  have he : (‖z‖ : ℂ) - z = ((‖z‖ - z.re : ℝ) : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [he]
  calc
    _ ≤ ‖((‖z‖ - z.re : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ = (‖z‖ - z.re) + |z.im| := by
      rw [Complex.norm_of_nonneg (sub_nonneg.mpr hlo), norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * |z.im| := by linarith

theorem boundary_factor_estimate (z : ℂ) (him : 0 < z.im) :
    ‖Complex.I * (‖z‖ : ℂ) / z - (if side z then Complex.I else -Complex.I)‖ ≤
      2 * z.im / ‖z‖ := by
  have hn : 0 < ‖z‖ := him.trans_le (Complex.im_le_norm z)
  have hz : z ≠ 0 := norm_pos_iff.mp hn
  apply (le_div_iff₀ hn).mpr
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hz]
  by_cases hp : 0 < z.re
  · simp only [side, hp, decide_true, ite_true]
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    simpa [abs_of_pos him] using norm_radial_sub z hp.le
  · simp only [side, hp, decide_false, Bool.false_eq_true, ite_false]
    have he : Complex.I * (‖z‖ : ℂ) - -Complex.I * z =
        Complex.I * ((‖-z‖ : ℂ) - -z) := by rw [norm_neg]; ring
    rw [he, norm_mul, Complex.norm_I, one_mul]
    simpa [Complex.neg_im, abs_neg, abs_of_pos him] using
      norm_radial_sub (-z) (by simpa only [Complex.neg_re, neg_nonneg] using le_of_not_gt hp)

private theorem sqrt_inversion {z : ℂ} (him : 0 < z.im) :
    Real.sqrt (-1 / z).im = Real.sqrt z.im / ‖z‖ := by
  have he : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg,
      Complex.normSq_eq_norm_sq]
  rw [he, Real.sqrt_div him.le, Real.sqrt_sq (norm_nonneg z)]

private theorem normalized_lead (C : Phase) (f : Pair) (i : Bool) (z : ℂ)
    (him : 0 < z.im) :
    (Real.sqrt z.im : ℂ) * invertLead C f i z =
      (C i (side z) * (Complex.I * (‖z‖ : ℂ) / z)) * normalize f (!i) (-1 / z) := by
  have hn : 0 < ‖z‖ := him.trans_le (Complex.im_le_norm z)
  have hz : z ≠ 0 := norm_pos_iff.mp hn
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi : (-Complex.I : ℂ)⁻¹ = Complex.I := by simp [Complex.inv_I]
  rw [invertLead, normalize, sqrt_inversion him, Complex.ofReal_div]
  simp only [div_eq_mul_inv, mul_inv_rev, hi]
  field_simp [hz, hnc]

theorem boundary_step {f : Pair} {C : Phase}
    (unit : ∀ i b, ‖C i b‖ = 1) {B A y : ℝ} (hB : 1 ≤ B) (_hA : 0 < A)
    (hy : 0 < y) (i : Bool) (z : ℂ) (hs : Safe B y z)
    (est : ‖f i z - invertLead C f i z‖ ≤ A * y ^ ((-1:ℝ)/8) ∧
      ‖f (!i) (-1 / z)‖ ≤ A * y ^ ((-9:ℝ)/8)) :
    ‖normalize f i z - boundaryPhase C i (side z) * normalize f (!i) (-1/z)‖ ≤
      (Real.sqrt B * A + 2 * B ^ 3 * Real.sqrt B * A) * toll y := by
    have hBp : 0 < B := by linarith
    have hBs : 0 < Real.sqrt B := Real.sqrt_pos.2 hBp
    have him : 0 < z.im := (div_pos hy hBp).trans_le hs.2.2.1
    have hnorm : 0 < ‖z‖ := him.trans_le (Complex.im_le_norm z)
    have hnormB : 1 / B ≤ ‖z‖ := hs.1.trans (Complex.abs_re_le_norm z)
    have hinv : 1 / ‖z‖ ≤ B := by
      apply (div_le_iff₀ hnorm).mpr
      have := (div_le_iff₀ hBp).mp hnormB
      simpa [mul_comm] using this
    have hroot : Real.sqrt z.im ≤ Real.sqrt B * Real.sqrt y := by
      rw [← Real.sqrt_mul hBp.le]
      exact Real.sqrt_le_sqrt hs.2.2.2
    have hrootInv : Real.sqrt (-1 / z).im ≤ Real.sqrt B * Real.sqrt y * B := by
      rw [sqrt_inversion him, div_eq_mul_one_div]
      gcongr
    have hfactor : ‖Complex.I * (‖z‖ : ℂ) / z - (if side z then Complex.I else -Complex.I)‖ ≤
        2 * B * B * y := by
      calc
        _ ≤ 2 * z.im / ‖z‖ := boundary_factor_estimate z him
        _ = 2 * z.im * (1 / ‖z‖) := by ring
        _ ≤ 2 * (B * y) * B := by gcongr; exact hs.2.2.2
        _ = _ := by ring
    obtain ⟨he, hf⟩ := est
    have hfirst : ‖(Real.sqrt z.im : ℂ) * (f i z - invertLead C f i z)‖ ≤
        Real.sqrt B * A * toll y := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ (Real.sqrt B * Real.sqrt y) * (A * y ^ ((-1:ℝ)/8)) := by gcongr
        _ = (Real.sqrt B * A) * (Real.sqrt y * y ^ ((-1:ℝ)/8)) := by ring
        _ = _ := by rw [Real.sqrt_eq_rpow y, ← Real.rpow_add hy]; norm_num [toll]
    have hsecond : ‖(C i (side z) * (Complex.I * (‖z‖ : ℂ) / z) -
        boundaryPhase C i (side z)) * normalize f (!i) (-1 / z)‖ ≤
        2 * B ^ 3 * Real.sqrt B * A * toll y := by
      rw [boundaryPhase, ← mul_sub, norm_mul, norm_mul, unit, one_mul, normalize,
        norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ (2 * B * B * y) * ((Real.sqrt B * Real.sqrt y * B) *
            (A * y ^ ((-9:ℝ)/8))) := by gcongr
        _ = (2 * B ^ 3 * Real.sqrt B * A) *
            (y * (Real.sqrt y * y ^ ((-9:ℝ)/8))) := by ring
        _ = _ := by
          have hp : y * y ^ ((1:ℝ)/2 + (-9:ℝ)/8) =
              y ^ ((1:ℝ) + (1/2 + (-9:ℝ)/8)) := by
            rw [Real.rpow_add hy 1 (1/2 + (-9:ℝ)/8), Real.rpow_one]
          rw [Real.sqrt_eq_rpow y, ← Real.rpow_add hy, hp]
          norm_num [toll]
    calc
      _ ≤ ‖normalize f i z - (Real.sqrt z.im : ℂ) * invertLead C f i z‖ +
          ‖(Real.sqrt z.im : ℂ) * invertLead C f i z -
            boundaryPhase C i (side z) * normalize f (!i) (-1 / z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.sqrt B * A * toll y + 2 * B ^ 3 * Real.sqrt B * A * toll y := by
        apply add_le_add
        · simpa only [normalize, mul_sub] using hfirst
        · rw [normalized_lead C f i z him, ← sub_mul]
          exact hsecond
      _ = _ := by ring

theorem CompactEstimate.transfer {h : ℝ} {f : Pair} {C : Phase}
    (a : CompactEstimate h f C) : Transfer h (normalize f) (boundaryPhase C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    cases b <;> simp [boundaryPhase, a.unit]
  · intro i z
    simp [normalize, Complex.add_im, a.per]
  · intro B hB
    have hBp : 0 < B := by linarith
    have hBs : 0 < Real.sqrt B := Real.sqrt_pos.2 hBp
    obtain ⟨A, r, hA, hr, est⟩ := a.bound B hB
    refine ⟨Real.sqrt B * A + 2 * B ^ 3 * Real.sqrt B * A, r, by positivity, hr, ?_⟩
    intro y hy hyr i z hs
    exact boundary_step a.unit hB hA hy i z hs (est y hy hyr i z hs)

#print axioms boundary_factor_estimate
#print axioms CompactEstimate.transfer

end
end KPR
