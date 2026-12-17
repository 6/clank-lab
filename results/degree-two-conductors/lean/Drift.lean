import Reduction
import Mathlib.Analysis.Calculus.MeanValue

namespace KPR

open Filter Topology

private theorem sqrt_height_drift {a b D : ℝ} (ha : 0 < a)
    (hsmall : D * Real.sqrt a ≤ 1)
    (hheight : |b - a| ≤ D * a * Real.sqrt a) :
    |Real.sqrt b - Real.sqrt a| ≤ D * a ∧ Real.sqrt b ≤ 2 * Real.sqrt a := by
  have hscale : D * a * Real.sqrt a ≤ a := by
    calc
      D * a * Real.sqrt a = a * (D * Real.sqrt a) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hsmall ha.le
      _ = a := mul_one a
  have hb : 0 ≤ b := by
    have h := (abs_le.mp (hheight.trans hscale)).1
    linarith
  have hfactor :
      |Real.sqrt b - Real.sqrt a| * (Real.sqrt b + Real.sqrt a) = |b - a| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg a)),
      ← abs_mul]
    congr 1
    calc
      (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) =
          (Real.sqrt b)^2 - (Real.sqrt a)^2 := by ring
      _ = b - a := by rw [Real.sq_sqrt hb, Real.sq_sqrt ha.le]
  have hroot : |Real.sqrt b - Real.sqrt a| ≤ D * a := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 ha)
    calc
      |Real.sqrt b - Real.sqrt a| * Real.sqrt a ≤
          |Real.sqrt b - Real.sqrt a| * (Real.sqrt b + Real.sqrt a) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.sqrt_nonneg b)) (abs_nonneg _)
      _ = |b - a| := hfactor
      _ ≤ D * a * Real.sqrt a := hheight
  refine ⟨hroot, ?_⟩
  have hscale' : D * a ≤ Real.sqrt a := by
    calc
      D * a = (D * Real.sqrt a) * Real.sqrt a := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt ha.le]
      _ ≤ 1 * Real.sqrt a := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg a)
      _ = Real.sqrt a := one_mul _
  linarith [le_abs_self (Real.sqrt b - Real.sqrt a), hroot.trans hscale']

private theorem pole_drift_bound {a b D B C : ℝ} {p q : ℂ}
    (ha : 0 < a) (hsmall : D * Real.sqrt a ≤ 1)
    (hheight : |b - a| ≤ D * a * Real.sqrt a)
    (hbase : ‖p‖ ≤ B * a ^ ((-3 : ℝ) / 4))
    (hdiff : ‖q - p‖ ≤ C * a ^ ((-1 : ℝ) / 4)) :
    ‖(Real.sqrt b : ℂ) * q - (Real.sqrt a : ℂ) * p‖ ≤
      (2 * C + D * B) * a ^ ((1 : ℝ) / 4) := by
  obtain ⟨hroot, hrootBound⟩ := sqrt_height_drift ha hsmall hheight
  have hquarter₁ : Real.sqrt a * a ^ ((-1 : ℝ) / 4) = a ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    congr 1
    norm_num
  have hquarter₂ : a * a ^ ((-3 : ℝ) / 4) = a ^ ((1 : ℝ) / 4) := by
    conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1
    norm_num
  calc
    ‖(Real.sqrt b : ℂ) * q - (Real.sqrt a : ℂ) * p‖ =
        ‖(Real.sqrt b : ℂ) * (q - p) + ((Real.sqrt b : ℂ) - (Real.sqrt a : ℂ)) * p‖ := by
      congr 1
      ring
    _ ≤ ‖(Real.sqrt b : ℂ) * (q - p)‖ +
        ‖((Real.sqrt b : ℂ) - (Real.sqrt a : ℂ)) * p‖ := norm_add_le _ _
    _ ≤ (2 * Real.sqrt a) * (C * a ^ ((-1 : ℝ) / 4)) +
        (D * a) * (B * a ^ ((-3 : ℝ) / 4)) := by
      rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg b)]
      exact add_le_add
        (mul_le_mul hrootBound hdiff (norm_nonneg _) ((Real.sqrt_nonneg b).trans hrootBound))
        (mul_le_mul hroot hbase (norm_nonneg _) ((abs_nonneg _).trans hroot))
    _ = (2 * C + D * B) * a ^ ((1 : ℝ) / 4) := by
      calc
        _ = 2 * C * (Real.sqrt a * a ^ ((-1 : ℝ) / 4)) +
            D * B * (a * a ^ ((-3 : ℝ) / 4)) := by ring
        _ = _ := by rw [hquarter₁, hquarter₂, add_mul]

/-- A height change of order `y * sqrt y` preserves cancellation of the
weighted polar terms when their unweighted difference is of order `y ^ (-1/4)`. -/
theorem pole_drift {z w : ℕ → ℂ} {P : ℂ → ℂ} {D B C : ℝ}
    (pos : ∀ n, 0 < (z n).im)
    (small : Tendsto (fun n => (z n).im) atTop (𝓝 0))
    (height : ∀ᶠ n in atTop, |(w n).im - (z n).im| ≤ D * (z n).im * Real.sqrt (z n).im)
    (base : ∀ᶠ n in atTop, ‖P (z n)‖ ≤ B * (z n).im ^ ((-3 : ℝ) / 4))
    (diff : ∀ᶠ n in atTop, ‖P (w n) - P (z n)‖ ≤ C * (z n).im ^ ((-1 : ℝ) / 4)) :
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) * P (w n) -
      (Real.sqrt (z n).im : ℂ) * P (z n)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n => D * Real.sqrt (z n).im) atTop (𝓝 0) := by
    simpa using small.sqrt.const_mul D
  have hquarter : Tendsto (fun n => (z n).im ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (x := (0 : ℝ)) (q := (1 : ℝ) / 4)
      (Or.inr (by norm_num))).tendsto.comp small
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using h
  have hbound := hquarter.const_mul (2 * C + D * B)
  rw [mul_zero] at hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hscale.eventually_lt tendsto_const_nhds (zero_lt_one : (0 : ℝ) < 1),
    height, base, diff] with n hs hh hb hd
  exact pole_drift_bound (pos n) hs.le hh hb hd

/-- A fixed multiple of the `Near` window gives both displacement bounds
at heights at most one. -/
theorem pole_near_bounds {z w : ℂ} {t D : ℝ}
    (pos : 0 < z.im) (small : z.im ≤ 1)
    (near : ‖w - (z + (t * z.im : ℝ))‖ ≤ D * z.im ^ ((3 : ℝ) / 2)) :
    |w.im - z.im| ≤ D * z.im * Real.sqrt z.im ∧ ‖w - z‖ ≤ (D + |t|) * z.im := by
  have hp : z.im ^ ((3 : ℝ) / 2) = z.im * Real.sqrt z.im := by
    rw [Real.sqrt_eq_rpow]
    conv_rhs => lhs; rw [← Real.rpow_one z.im]
    rw [← Real.rpow_add pos]
    congr 1
    norm_num
  have h : ‖w - (z + (t * z.im : ℝ))‖ ≤ D * z.im * Real.sqrt z.im := by
    rw [hp, ← mul_assoc] at near
    exact near
  have him : |w.im - z.im| ≤ ‖w - (z + (t * z.im : ℝ))‖ := by
    simpa using Complex.abs_im_le_norm (w - (z + (t * z.im : ℝ)))
  refine ⟨him.trans h, ?_⟩
  have hs : Real.sqrt z.im ≤ 1 := by
    simpa using Real.sqrt_le_sqrt small
  have hD : 0 ≤ D * z.im := by
    have hd : 0 ≤ D * z.im * Real.sqrt z.im := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left hd (Real.sqrt_pos.2 pos)
  calc
    ‖w - z‖ ≤ ‖w - (z + (t * z.im : ℝ))‖ + ‖(z + (t * z.im : ℝ)) - z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * z.im * Real.sqrt z.im + |t| * z.im := by
      apply add_le_add h
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos pos]
    _ ≤ D * z.im + |t| * z.im := by
      simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left hs hD) (le_refl (|t| * z.im))
    _ = (D + |t|) * z.im := (add_mul _ _ _).symm

/-- A uniform complex derivative bound on the joining segment gives the
required bound for the unweighted difference. -/
theorem pole_diff_of_deriv {z w : ℂ} {P : ℂ → ℂ} {A M : ℝ}
    (pos : 0 < z.im) (close : ‖w - z‖ ≤ A * z.im)
    (hderiv : ∀ u ∈ segment ℝ z w,
      DifferentiableAt ℂ P u ∧ ‖deriv P u‖ ≤ M * z.im ^ ((-5 : ℝ) / 4)) :
    ‖P w - P z‖ ≤ (M * A) * z.im ^ ((-1 : ℝ) / 4) := by
  have hz : z ∈ segment ℝ z w := left_mem_segment ℝ z w
  have hw : w ∈ segment ℝ z w := right_mem_segment ℝ z w
  have hM : 0 ≤ M * z.im ^ ((-5 : ℝ) / 4) := (norm_nonneg _).trans (hderiv z hz).2
  have hpow : z.im ^ ((-5 : ℝ) / 4) * z.im = z.im ^ ((-1 : ℝ) / 4) := by
    rw [← Real.rpow_add_one pos.ne']
    congr 1
    norm_num
  calc
    ‖P w - P z‖ ≤ (M * z.im ^ ((-5 : ℝ) / 4)) * ‖w - z‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (hderiv u hu).1) (fun u hu => (hderiv u hu).2)
        (convex_segment (𝕜 := ℝ) z w) hz hw
    _ ≤ (M * z.im ^ ((-5 : ℝ) / 4)) * (A * z.im) :=
      mul_le_mul_of_nonneg_left close hM
    _ = (M * A) * (z.im ^ ((-5 : ℝ) / 4) * z.im) := by ring
    _ = _ := by rw [hpow]

/-- The normalized window also implies the bound by a fixed multiple
of the `Near` radius. -/
theorem pole_near_of_normalized {z w : ℂ} {t D : ℝ} (pos : 0 < z.im)
    (near : ‖(w - z) / (z.im : ℂ) - (t : ℂ)‖ ≤ D * Real.sqrt z.im) :
    ‖w - (z + (t * z.im : ℝ))‖ ≤ D * z.im ^ ((3 : ℝ) / 2) := by
  have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have heq :
      w - (z + (t * z.im : ℝ)) = ((w - z) / (z.im : ℂ) - (t : ℂ)) * (z.im : ℂ) := by
    rw [sub_mul, div_mul_cancel₀ _ hz, Complex.ofReal_mul]
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  calc
    _ ≤ (D * Real.sqrt z.im) * z.im := mul_le_mul_of_nonneg_right near pos.le
    _ = D * (Real.sqrt z.im * z.im) := mul_assoc _ _ _
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one pos.ne']
      congr 2
      norm_num

/-- Pole drift along a fixed multiple of the `Near` window, given a
uniform derivative bound on the joining segments. -/
theorem pole_drift_of_near {z w : ℕ → ℂ} {P : ℂ → ℂ} {t D B M : ℝ}
    (pos : ∀ n, 0 < (z n).im)
    (small : Tendsto (fun n => (z n).im) atTop (𝓝 0))
    (near : ∀ᶠ n in atTop,
      ‖w n - (z n + (t * (z n).im : ℝ))‖ ≤ D * (z n).im ^ ((3 : ℝ) / 2))
    (base : ∀ᶠ n in atTop, ‖P (z n)‖ ≤ B * (z n).im ^ ((-3 : ℝ) / 4))
    (hderiv : ∀ᶠ n in atTop, ∀ u ∈ segment ℝ (z n) (w n),
      DifferentiableAt ℂ P u ∧ ‖deriv P u‖ ≤ M * (z n).im ^ ((-5 : ℝ) / 4)) :
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) * P (w n) -
      (Real.sqrt (z n).im : ℂ) * P (z n)) atTop (𝓝 0) := by
  have hbounds : ∀ᶠ n in atTop,
      |(w n).im - (z n).im| ≤ D * (z n).im * Real.sqrt (z n).im ∧
      ‖w n - z n‖ ≤ (D + |t|) * (z n).im := by
    filter_upwards [small.eventually_lt tendsto_const_nhds (zero_lt_one : (0 : ℝ) < 1),
      near] with n hn hw
    exact pole_near_bounds (pos n) hn.le hw
  apply pole_drift pos small (hbounds.mono fun _ h => h.1) base
  filter_upwards [hbounds, hderiv] with n hn hd
  exact pole_diff_of_deriv (pos n) hn.2 hd

#print axioms pole_drift
#print axioms pole_near_bounds
#print axioms pole_diff_of_deriv
#print axioms pole_near_of_normalized
#print axioms pole_drift_of_near

end KPR
