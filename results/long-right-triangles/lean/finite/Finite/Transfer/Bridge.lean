import RealPlane

/-! Placements in the stereographic chart of `Graham.mono`. -/
noncomputable section
open Complex Topology

namespace Graham.Transfer

/-- The stereographic parametrization of the unit circle omitting `(-1, 0)`. -/
def stereo (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

lemma stereo_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma stereo_norm_sq (t : ℝ) :
    (stereo t).re * (stereo t).re + (stereo t).im * (stereo t).im = 1 := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  field_simp [hd]
  ring

lemma stereo_norm (t : ℝ) : ‖stereo t‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, stereo_norm_sq, Real.sqrt_one]

lemma stereo_re_ne_neg_one (t : ℝ) : (stereo t).re ≠ -1 := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  intro h
  rw [div_eq_iff hd] at h
  nlinarith

lemma stereo_slope (t : ℝ) : (stereo t).im = t * (1 + (stereo t).re) := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  simp only [stereo]
  field_simp [hd]
  ring

lemma stereo_unique {t u v : ℝ} (huv : u * u + v * v = 1) (hu : u ≠ -1)
    (hv : v = t * (1 + u)) : u = (stereo t).re ∧ v = (stereo t).im := by
  have h1u : 1 + u ≠ 0 := by intro h; apply hu; linarith
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := (stereo_denom_pos t).ne'
  have hu_eq : u = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [eq_div_iff hd]
    have hsq : (1 - u) * (1 + u) = t ^ 2 * (1 + u) * (1 + u) := by
      calc
        (1 - u) * (1 + u) = 1 - u * u := by ring
        _ = v * v := by linarith
        _ = t ^ 2 * (1 + u) * (1 + u) := by rw [hv]; ring
    have hlin : 1 - u = t ^ 2 * (1 + u) := mul_right_cancel₀ h1u hsq
    linarith
  refine ⟨hu_eq, ?_⟩
  rw [hv, hu_eq]
  simp only [stereo]
  field_simp [hd]
  ring

lemma continuous_stereo : Continuous stereo := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => (stereo_denom_pos t).ne'
  have hre : Continuous (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 2)) hd
  have him : Continuous (fun t : ℝ => 2 * t / (1 + t ^ 2)) :=
    (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_pow 2)) hd
  have hmk : stereo = fun t => Complex.ofReal ((1 - t ^ 2) / (1 + t ^ 2)) +
      Complex.ofReal (2 * t / (1 + t ^ 2)) * Complex.I := by
    funext t
    apply Complex.ext <;>
      simp only [stereo, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hmk]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

lemma mono_iff_stereo (h : ℝ) (c : Colouring ℝ) (p : Plane ℝ) (t : ℝ) :
    mono h c p t ↔
      c p = c (p.1 + (stereo t).re, p.2 + (stereo t).im) ∧
      c p = c (p.1 - h * (stereo t).im, p.2 + h * (stereo t).re) := by
  constructor
  · rintro ⟨u, v, huv, hu, hv, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := stereo_unique huv hu hv
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(stereo t).re, (stereo t).im, stereo_norm_sq t, stereo_re_ne_neg_one t,
      stereo_slope t, h1, h2⟩

lemma mono_comp_point_iff (h : ℝ) (c : ℂ → Fin 3) (p : Plane ℝ) (t : ℝ) :
    mono h (c ∘ point) p t ↔
      c (point p) = c (point p + stereo t) ∧
      c (point p) = c (point p + Complex.I * (h : ℂ) * stereo t) := by
  rw [mono_iff_stereo]
  have h1 : point (p.1 + (stereo t).re, p.2 + (stereo t).im) = point p + stereo t := by
    apply Complex.ext <;> simp [point]
  have h2 : point (p.1 - h * (stereo t).im, p.2 + h * (stereo t).re) =
      point p + Complex.I * (h : ℂ) * stereo t := by
    apply Complex.ext
    · simp [point]; ring
    · simp [point]
  simp only [Function.comp_apply, h1, h2]

#print axioms mono_comp_point_iff

end Graham.Transfer
