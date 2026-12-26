import Mathlib
open Real Set

lemma arccos_tangent {t p : ℝ} (ht0 : 0 < t) (ht : t < π/2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    arccos p ≤ t - (p - cos t) / sin t := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  set u := arccos p with hu
  have hu0 : 0 ≤ u := arccos_nonneg p
  have hu1 : u ≤ π/2 := arccos_le_pi_div_two.2 hp0
  have hcu : cos u = p := cos_arccos (by linarith) hp1
  have key : cos u ≤ cos t - sin t * (u - t) := by
    have hc : ConcaveOn ℝ (Icc 0 (π/2)) cos :=
      strictConcaveOn_cos_Icc.concaveOn.subset
        (Icc_subset_Icc (by linarith [pi_pos]) le_rfl) (convex_Icc _ _)
    have htm : t ∈ Icc 0 (π/2) := ⟨ht0.le, ht.le⟩
    have hum : u ∈ Icc 0 (π/2) := ⟨hu0, hu1⟩
    rcases lt_trichotomy u t with h | h | h
    · have := hc.le_slope_of_hasDerivAt hum htm h (hasDerivAt_cos t)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      nlinarith
    · rw [h]; simp
    · have := hc.slope_le_of_hasDerivAt htm hum h (hasDerivAt_cos t)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      nlinarith
  rw [hcu] at key
  have : (p - cos t) / sin t ≤ t - u := by
    rw [div_le_iff₀ hs]; nlinarith
  linarith

lemma cos_gt_chord {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) : 1 - 2*α < cos (π*α) := by
  have hp := pi_pos
  have hx : (0:ℝ) ∈ Icc (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hy : π/2 ∈ Icc (-(π/2)) (π/2) := ⟨by linarith, le_rfl⟩
  have hne : (0:ℝ) ≠ π/2 := by positivity
  have h := strictConcaveOn_cos_Icc.2 hx hy hne (by linarith : (0:ℝ) < 1 - 2*α)
    (by linarith : (0:ℝ) < 2*α) (by ring)
  simp only [smul_eq_mul, cos_zero, cos_pi_div_two] at h
  have e : (1 - 2*α) * 0 + 2*α * (π/2) = π*α := by ring
  rw [e] at h; linarith

/-- Parameters `a < 1 < b` of the example. -/
lemma params {α : ℝ} (h0 : 0 < α) (h1 : α < 1/2) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ cos (π*α) ≤ a ∧
      α * ((1 - a^2)/a) = (1-α) * ((b^2-1)/b) ∧
      (1-α) * a * (b - cos (π*α)) < α * b * (a + cos (π*α)) := by
  have hch := cos_gt_chord h0 h1
  set κ := cos (π*α) with hκ
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by
    have := strictAntiOn_cos (a := 0) (b := π*α) ⟨le_rfl, pi_pos.le⟩
      ⟨by positivity, by nlinarith [pi_pos]⟩ (by positivity)
    simpa using this
  -- choose e
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ (1-α)*(1 + e - κ) < α*(1+κ) ∧
      (1-α)*(2*e) * κ ≤ α * (1-κ^2) := by
    have hA : 0 < α*(1+κ) - (1-α)*(1-κ) := by nlinarith
    have hB : 0 < α*(1-κ^2) := by apply mul_pos h0; nlinarith
    refine ⟨min ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2), by positivity, ?_, ?_⟩
    · have := min_le_left ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2)
      have hm : 0 < min ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2) := by positivity
      nlinarith
    · have := min_le_right ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2)
      have hm : 0 < min ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2) := by positivity
      set m := min ((α*(1+κ) - (1-α)*(1-κ))/2) (α*(1-κ^2)/2)
      have : (1-α)*(2*m)*κ ≤ 2*m := by
        have : (1-α)*κ ≤ 1 := by nlinarith
        nlinarith
      linarith
  set b := 1 + e with hb
  have hb1 : 1 < b := by linarith
  set P := (1-α) * ((b^2-1)/b) / α with hP
  have hQ : 0 < (b^2-1)/b := div_pos (by nlinarith) (by linarith)
  have hQ2 : (b^2-1)/b ≤ 2*e := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hP0 : 0 < P := by apply div_pos (mul_pos (by linarith) hQ) h0
  have hPκ : P * κ ≤ 1 - κ^2 := by
    have : P * α = (1-α) * ((b^2-1)/b) := by rw [hP]; field_simp
    have h3 : (1-α) * ((b^2-1)/b) * κ ≤ (1-α)*(2*e)*κ := by gcongr; linarith
    have : α * (P*κ) ≤ α * (1-κ^2) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  set s := √(P^2+4) with hs
  have hs2 : s^2 = P^2+4 := sq_sqrt (by positivity)
  have hsP : P < s := by apply lt_sqrt_of_sq_lt; linarith
  have hs3 : s < P + 2 := by rw [hs, sqrt_lt' (by linarith)]; nlinarith
  set a := (s - P)/2 with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have haP : 1 - a^2 = P * a := by rw [ha]; nlinarith
  have haκ : κ ≤ a := by
    by_contra h; push Not at h
    nlinarith [mul_pos hP0 ha0, mul_pos hP0 (sub_pos.2 h)]
  refine ⟨a, b, ha0, ha1, hb1, haκ, ?_, ?_⟩
  · rw [haP, mul_div_assoc, div_self ha0.ne', mul_one, hP]; field_simp
  · have h4 : (1-α)*(b-κ) < α*(1+κ) := by linarith
    have h5 : a * (1+κ) ≤ b*(a+κ) := by nlinarith
    have := mul_lt_mul_of_pos_left h4 ha0
    nlinarith
