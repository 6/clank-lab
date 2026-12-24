import CriticalAngle.Uniform

/-! # `AttachmentAtCriticalAngle`, from Definition 15.7.3 and Proposition 15.4.3 -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ}

theorem dist_P₀ {θ : ℝ} (hc : Real.cos θ ≠ 0) (y : ℂ) : D.ξ₀ - dist y 0 ≤ dist y (D.P₀ θ) := by
  have h1 : (D.P₀ θ).re = D.ξ₀ := by
    simp only [Data.P₀, wedgeDir, re_ofReal_mul]; field_simp
  have h2 : |y.re - D.ξ₀| ≤ dist y (D.P₀ θ) := by
    rw [Complex.dist_eq, ← h1, ← sub_re]; exact abs_re_le_norm _
  have h3 : y.re ≤ dist y 0 := by rw [dist_zero_right]; exact re_le_norm y
  linarith [neg_abs_le (y.re - D.ξ₀)]

/-- One step of the critical sequence: below `θ_c` separation fails, and by Proposition 15.4.3 it fails
near the vertex. -/
theorem near_contact (critical_lt : Cited.CriticalLt) (shock_off_wedge : Cited.ShockOffWedge)
    (h : D.θd < θc D) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ, (D.θd + θc D) / 2 ≤ θ ∧ θc D - ε ≤ θ ∧ θ < Real.pi / 2 ∧ ∃ R : Admissible D θ,
      ∃ x ∈ R.Γshock, ∃ y ∈ segment ℝ (0 : ℂ) (R.T₄ * wedgeDir θ), dist y 0 < ε ∧ dist x y < ε := by
  obtain ⟨r₁, hr₁, H⟩ := shock_off_wedge D
  have hc := critical_lt D
  set α := max (θc D - ε) ((D.θd + θc D) / 2) with hα
  have hα1 : α < θc D := max_lt (by linarith) (by linarith)
  have hα2 : (D.θd + θc D) / 2 ≤ α := le_max_right _ _
  have hnot : α ∉ separationAngles D := notMem_of_lt_csInf hα1 ⟨D.θd, fun _ h => h.1.1.le⟩
  have hmem : α ∈ Ioc D.θd (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h2 : ¬ ∀ r > 0, ∃ ε > 0, ∀ θ ∈ Ico α (Real.pi / 2),
      ∀ R : Admissible D θ, ∀ x ∈ R.Γshock, ∀ y ∈ segment ℝ (0 : ℂ) (R.T₄ * wedgeDir θ),
        r ≤ dist y (D.P₀ θ) → ε ≤ dist x y := fun h => hnot ⟨hmem, h⟩
  push Not at h2
  obtain ⟨r, hr, h3⟩ := h2
  obtain ⟨C, hC, HC⟩ := H (min (min r (r₁ / 20)) ε)
    ⟨by positivity, by linarith [min_le_left (min r (r₁ / 20)) ε, min_le_right r (r₁ / 20)]⟩
  obtain ⟨θ, hθ, R, x, hx, y, hy, h4, h5⟩ := h3 (min ε (1 / C)) (by positivity)
  refine ⟨θ, hα2.trans hθ.1, (le_max_left _ _).trans hθ.1, hθ.2, R, x, hx, y, hy, ?_,
    h5.trans_le (min_le_left _ _)⟩
  by_contra hcon
  have := HC θ ⟨by linarith [hθ.1], hθ.2⟩ R x hx y hy
    (((min_le_left _ _).trans (min_le_left _ _)).trans h4) ((min_le_right _ _).trans (not_lt.1 hcon))
  exact absurd (h5.trans_le (min_le_right _ _)) (not_lt.2 this)

/-- `AttachmentAtCriticalAngle`. -/
theorem attachment_input (cited : Cited.Near) (critical_lt : Cited.CriticalLt)
    (shock_off_wedge : Cited.ShockOffWedge) (D : Data) : AttachmentAtCriticalAngle (Adm D) D.θd (θc D) := by
  intro h
  have hc := critical_lt D
  set σ := (θc D - D.θd) / 2 with hσd
  have hσ : 0 < σ := by linarith
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  obtain ⟨K, HK⟩ := slope_bound cited D hσ (by linarith)
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose θ h1 h2 h3 R x hx y hy h4 h5 using fun n : ℕ => near_contact critical_lt shock_off_wedge h (hε n)
  have hθ : ∀ n, θ n ∈ Ioo D.θd (Real.pi / 2) := fun n => ⟨by linarith [h1 n], h3 n⟩
  choose F hF1 hF2 using fun n => exists_unfolds cited (hθ n) (R n)
  have hAdm : ∀ n, Adm D (F n) := fun n => by
    have := hF2 n
    have he := hF1 n
    revert this
    generalize R n = R'
    revert R'
    rw [← he]
    exact fun R' hR' => ⟨by rw [he]; exact hθ n, R', hR'⟩
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨F, fun n => ⟨hAdm n, by rw [hF1]; exact h3 n, (hAdm n).foot_pos⟩, ?_, ?_⟩
  · simp only [hF1]
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [(tendsto_order.1 hlim).2 (θc D - a) (by linarith)] with n hn
      linarith [h2 n]
    · intro β hβ
      obtain ⟨θ', hθ', hlt⟩ := exists_lt_of_csInf_lt ⟨_, pi_div_two_mem D (θd_mem cited.localTheory D).2⟩ hβ
      have hξ := D.ξ₀_pos
      obtain ⟨ε, hε', He⟩ := hθ'.2 (D.ξ₀ / 2) (by positivity)
      filter_upwards [(tendsto_order.1 hlim).2 (min ε (D.ξ₀ / 2)) (by positivity)] with n hn
      by_contra hcon
      have h6 := He (θ n) ⟨hlt.le.trans (not_lt.1 hcon), h3 n⟩ (R n) (x n) (hx n) (y n) (hy n)
        (by linarith [dist_P₀ (D := D) (cos_pos_of (hθ n)).ne' (y n), h4 n,
          hn.trans_le (min_le_right _ _)])
      linarith [h5 n, hn.trans_le (min_le_left _ _)]
  · have hb : ∀ n, |(F n).f 0| ≤ 2 * (1 + K) * (1 / ((n : ℝ) + 1)) := by
      intro n
      obtain ⟨g, hg⟩ := Shape.exists cited (hθ n) (hF2 n)
      have hr : D.θd + σ ≤ θ n := by linarith [h1 n]
      have h0 : (0 : ℝ) ∈ Ioo (T₂ (R n)) (T₁ (R n)) :=
        ⟨T₂_neg (hθ n) _, hm.trans_le (Hm _ hr (h3 n) _)⟩
      rw [hg.eq 0 ⟨h0.1.le, h0.2⟩]
      obtain ⟨h6, h7⟩ := (hg.mem _).1 (hx n)
      have hnx : ‖x n‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
        have := dist_triangle (x n) (y n) 0
        rw [dist_zero_right] at this
        linarith [h4 n, h5 n]
      have h8 := (HK _ hr (h3 n) (R n) (F n) g hg).dist_le_mul 0 ⟨h0.1.le, h0.2.le⟩
        _ ⟨h6.1.le, h6.2.le⟩
      rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, ← h7] at h8
      have h9 := abs_dot_dir_le (θ n) (x n)
      have h10 := abs_dot_nor_le (θ n) (x n)
      have h11 := abs_sub_abs_le_abs_sub (g 0) (dot (wedgeNormal (θ n)) (x n))
      have h12 : (K : ℝ) * |dot (wedgeDir (θ n)) (x n)| ≤ K * (2 * (1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (h9.trans hnx) K.2
      linarith
    refine squeeze_zero_norm hb ?_
    simpa using hlim.const_mul (2 * (1 + (K : ℝ)))

end CriticalAngle
