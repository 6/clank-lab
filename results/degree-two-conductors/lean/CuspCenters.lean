import Cusp

namespace KPR
open Filter Topology

noncomputable section

/-- Centers whose inversions have height one and real part `-nh`. -/
def cuspCenter (h : ℝ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) * (h : ℂ) - Complex.I)

theorem cuspCenter_im (h : ℝ) (n : ℕ) :
    (cuspCenter h n).im = (((n : ℝ) * h) ^ 2 + 1)⁻¹ := by
  simp [cuspCenter, one_div, Complex.inv_im, Complex.normSq_apply, pow_two]

theorem cuspCenter_pos (h : ℝ) (n : ℕ) : 0 < (cuspCenter h n).im := by
  rw [cuspCenter_im]
  positivity

theorem cuspCenter_small {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => (cuspCenter h n).im) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) * h) ^ 2 + 1) atTop atTop := by
    simpa only [pow_two] using
      tendsto_atTop_add_const_right atTop 1 (hx.atTop_mul_atTop₀ hx)
  simpa only [Function.comp_def, cuspCenter_im] using tendsto_inv_atTop_zero.comp hs

theorem cuspCenter_dir {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => (Real.sqrt (cuspCenter h n).im : ℂ) / cuspCenter h n)
      atTop (𝓝 1) := by
  have hy := cuspCenter_small hh
  have ha := ((tendsto_const_nhds (x := (1 : ℝ))).sub hy).sqrt.ofReal
  have hb := hy.sqrt.ofReal.mul (tendsto_const_nhds (x := Complex.I))
  have hlim := ha.sub hb
  simp only [sub_zero, Real.sqrt_one, Complex.ofReal_one, Real.sqrt_zero, Complex.ofReal_zero,
    zero_mul] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  let y := (cuspCenter h n).im
  let x : ℝ := (n : ℝ) * h
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hh.le
  have hxy : y * (x ^ 2 + 1) = 1 := by
    dsimp [y, x]
    rw [cuspCenter_im]
    exact inv_mul_cancel₀ (by positivity)
  have hsquare : (Real.sqrt y * x) ^ 2 = 1 - y := by
    rw [mul_pow, Real.sq_sqrt (cuspCenter_pos h n).le]
    calc
      y * x ^ 2 = y * (x ^ 2 + 1) - y := by ring
      _ = 1 - y := by rw [hxy]
  have hroot : Real.sqrt (1 - y) = Real.sqrt y * x := by
    rw [← hsquare, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hx)]
  change (Real.sqrt (1 - y) : ℂ) - (Real.sqrt y : ℂ) * Complex.I =
    (Real.sqrt y : ℂ) / cuspCenter h n
  rw [hroot, Complex.ofReal_mul]
  simp [x, cuspCenter, div_eq_mul_inv, mul_sub]

theorem cuspCenter_inversion (h : ℝ) (n : ℕ) :
    -1 / cuspCenter h n = -((n : ℂ) * (h : ℂ)) + Complex.I := by
  simp [cuspCenter, div_eq_mul_inv, sub_eq_neg_add]

/-- A real normalized displacement preserves the asymptotic relative height and
direction. Normalizing by the center square root makes both limits regular. -/
theorem cusp_multiplier_of_offset {z w : ℕ → ℂ} {t : ℝ}
    (pos : ∀ n, 0 < (z n).im)
    (small : Tendsto (fun n => (z n).im) atTop (𝓝 0))
    (dir : Tendsto (fun n => (Real.sqrt (z n).im : ℂ) / z n) atTop (𝓝 1))
    (offset : Tendsto (fun n => (w n - z n) / ((z n).im : ℂ)) atTop (𝓝 (t : ℂ))) :
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) / (-Complex.I * w n)) atTop (𝓝 Complex.I) ∧
      (∀ᶠ n in atTop, 0 < (w n).im) ∧ (∀ᶠ n in atTop, 0 < (w n).re) := by
  let y : ℕ → ℝ := fun n => (z n).im
  let d : ℕ → ℂ := fun n => (w n - z n) / (y n : ℂ)
  have hd : Tendsto d atTop (𝓝 (t : ℂ)) := offset
  have hs : Tendsto (fun n => (Real.sqrt (y n) : ℂ)) atTop (𝓝 0) := by
    simpa using small.sqrt.ofReal
  have hheight : Tendsto (fun n => (w n).im / y n) atTop (𝓝 1) := by
    have hi := ((Complex.continuous_im.tendsto (t : ℂ)).comp hd).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [Complex.ofReal_im, zero_add, Function.comp_def] at hi
    refine hi.congr' (Eventually.of_forall fun n => ?_)
    have hn : y n ≠ 0 := (pos n).ne'
    rw [show (d n).im = ((w n).im - y n) / y n by
      simp [d, y, Complex.div_ofReal_im]]
    field_simp
    ring
  have hwim : ∀ᶠ n in atTop, 0 < (w n).im := by
    filter_upwards [hheight.eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact (div_pos_iff_of_pos_right (pos n)).mp hn
  have hdirection : Tendsto (fun n => w n / (Real.sqrt (y n) : ℂ)) atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x := (1 : ℂ))).div dir one_ne_zero
    have hl := hc.add (hd.mul hs)
    simp only [div_one, mul_zero, add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    have hs0 : (Real.sqrt (y n) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (pos n)).ne'
    have hy0 : (y n : ℂ) ≠ 0 := by exact_mod_cast (pos n).ne'
    have hsq : (Real.sqrt (y n) : ℂ) ^ 2 = (y n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (pos n).le
    have hshift : d n * (Real.sqrt (y n) : ℂ) =
        (w n - z n) / (Real.sqrt (y n) : ℂ) := by
      change (w n - z n) / (y n : ℂ) * _ = _
      field_simp
      rw [← hsq]
    change 1 / ((Real.sqrt (y n) : ℂ) / z n) + d n * (Real.sqrt (y n) : ℂ) = _
    rw [one_div_div, hshift, ← add_div]
    congr 1
    ring
  have hwre : ∀ᶠ n in atTop, 0 < (w n).re := by
    have hr := (Complex.continuous_re.tendsto (1 : ℂ)).comp hdirection
    simp only [Complex.one_re, Function.comp_def, Complex.div_ofReal_re] at hr
    filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (pos n))).mp hn
  refine ⟨?_, hwim, hwre⟩
  have hnum := hheight.sqrt.ofReal
  have hden := (tendsto_const_nhds (x := -Complex.I)).mul hdirection
  simp only [Real.sqrt_one, Complex.ofReal_one] at hnum
  simp only [mul_one] at hden
  have hm := hnum.div hden (neg_ne_zero.mpr Complex.I_ne_zero)
  have hi : (1 : ℂ) / (-Complex.I) = Complex.I := by simp [one_div, Complex.inv_I]
  rw [hi] at hm
  refine hm.congr' ?_
  filter_upwards [hwim] with n hn
  have hs0 : (Real.sqrt (y n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (pos n)).ne'
  change (Real.sqrt ((w n).im / y n) : ℂ) / (-Complex.I * (w n / (Real.sqrt (y n) : ℂ))) = _
  rw [Real.sqrt_div hn.le, Complex.ofReal_div, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ hs0 _ _

theorem cuspCenter_multiplier {h t : ℝ} (hh : 0 < h) {w : ℕ → ℂ}
    (offset : Tendsto (fun n => (w n - cuspCenter h n) / ((cuspCenter h n).im : ℂ))
      atTop (𝓝 (t : ℂ))) :
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) / (-Complex.I * w n)) atTop (𝓝 Complex.I) ∧
      (∀ᶠ n in atTop, 0 < (w n).im) ∧ (∀ᶠ n in atTop, 0 < (w n).re) :=
  cusp_multiplier_of_offset (cuspCenter_pos h) (cuspCenter_small hh) (cuspCenter_dir hh) offset

#print axioms cuspCenter
#print axioms cuspCenter_im
#print axioms cuspCenter_pos
#print axioms cuspCenter_small
#print axioms cuspCenter_dir
#print axioms cuspCenter_inversion
#print axioms cusp_multiplier_of_offset
#print axioms cuspCenter_multiplier

end
end KPR
