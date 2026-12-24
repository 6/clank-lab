import CriticalAngle.Shape

/-! # Uniform constants on `[θ_d + σ, π/2)`, and four inputs of `main_of_cited` -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ}

theorem range_mem {σ : ℝ} (hσ : 0 < σ) {F : Flow} (hr : InRange D.θd σ F) :
    F.θ ∈ Ioo D.θd (Real.pi / 2) := ⟨by linarith [hr.1], hr.2.1⟩

theorem pos_of_mem (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) : 0 < θ := D.θd_nonneg.trans_lt hθ.1

theorem cos_pos_of (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pos_of_mem hθ, Real.pi_pos], hθ.2⟩

theorem sin_pos_of (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi (pos_of_mem hθ) (by linarith [hθ.2, Real.pi_pos])

theorem sin_ge {σ : ℝ} (hσ : 0 < σ) (h1 : D.θd + σ ≤ θ) (h2 : θ < Real.pi / 2) :
    0 < Real.sin σ ∧ Real.sin σ ≤ Real.sin θ := by
  have h0 := D.θd_nonneg
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hσ (by linarith [Real.pi_pos]),
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2.le (by linarith)⟩

theorem T₂_neg (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (R : Admissible D θ) : T₂ R < 0 := by
  rw [T₂_eq]; exact mul_neg_of_neg_of_pos R.P₂_re (cos_pos_of hθ)

/-- `T(P₁)` is bounded below by a positive constant. -/
theorem T₁_lower (cited : Cited.Near) (D : Data) {σ : ℝ} (hσ : 0 < σ) : ∃ m > 0, ∀ θ, D.θd + σ ≤ θ →
    θ < Real.pi / 2 → ∀ R : Admissible D θ, m ≤ T₁ R := by
  obtain ⟨p, hc, hp, h0⟩ := cited.point_P₁ D
  have hsub : Icc (D.θd + σ) (Real.pi / 2) ⊆ Icc D.θd (Real.pi / 2) :=
    Icc_subset_Icc_left (by linarith)
  have hcont : ContinuousOn (fun θ => dot (wedgeDir θ) (p θ)) (Icc (D.θd + σ) (Real.pi / 2)) := by
    have hp1 := continuous_re.comp_continuousOn (hc.mono hsub)
    have hp2 := continuous_im.comp_continuousOn (hc.mono hsub)
    simp only [dot, wedgeDir]
    exact (Real.continuous_cos.continuousOn.mul hp1).add (Real.continuous_sin.continuousOn.mul hp2)
  obtain ⟨m, hm, H⟩ := isCompact_Icc.exists_forall_le' hcont (a := 0)
    fun θ hθ => h0 θ ⟨by linarith [hθ.1], hθ.2⟩
  refine ⟨m, hm, fun θ h1 h2 R => ?_⟩
  rw [T₁, hp θ ⟨by linarith, h2⟩ R]
  exact H θ ⟨h1, h2.le⟩

/-- The speed `q₂` of the weak state (2) is bounded. -/
theorem q₂_bound (cited : Cited.Near) (D : Data) : ∃ B > 0, ∀ θ ∈ Ioo D.θd (Real.pi / 2), ∀ R : Admissible D θ,
    |R.q₂| ≤ B := by
  obtain ⟨θ', hL, q, hq, -, hw⟩ := cited.localTheory D
  rw [← D.θd_eq_of_localTheory hL] at hq hw
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine ⟨max B 1, by positivity, fun θ hθ R => ?_⟩
  obtain ⟨h1, h2⟩ := hw θ hθ
  have he : (R.q₂ * wedgeDir θ - D.P₀ θ : ℂ) = q θ * wedgeDir θ - D.P₀ θ := by
    by_contra hne
    exact absurd (h2 _ R.state₂_is hne) (not_lt.2 (R.state₂_weak _ h1))
  have h3 := congrArg Complex.re (sub_left_injective he)
  rw [Data.re_polar, Data.re_polar] at h3
  rw [mul_right_cancel₀ (cos_pos_of hθ).ne' h3]
  exact (hB θ ⟨hθ.1.le, hθ.2.le⟩).trans (le_max_left _ _)

/-- The slope of `S₁` in the coordinates of the wedge. -/
theorem slope_S₁ (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (q₂ : ℝ) :
    dot (eS₁ D θ q₂) (wedgeNormal θ) / dot (eS₁ D θ q₂) (wedgeDir θ)
      = (D.u₁ * Real.cos θ - q₂) / (D.u₁ * Real.sin θ) := by
  have hs := sin_pos_of hθ
  have hu := D.u₁_pos
  have hl : ‖(D.u₁ : ℂ) - q₂ * wedgeDir θ‖⁻¹ ≠ 0 := by
    refine inv_ne_zero (norm_ne_zero_iff.2 fun h => ?_)
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [wedgeDir, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im,
      zero_re, zero_im] at h1 h2
    have h3 : q₂ = 0 := by
      rcases mul_eq_zero.1 (by linarith : q₂ * Real.sin θ = 0) with h | h
      · exact h
      · exact absurd h hs.ne'
    rw [h3] at h1; linarith
  rw [eS₁]
  generalize ‖(D.u₁ : ℂ) - q₂ * wedgeDir θ‖⁻¹ = l at hl ⊢
  have hsc := Real.sin_sq_add_cos_sq θ
  have e1 : dot (-((l : ℂ) * ⟨q₂ * Real.sin θ, D.u₁ - q₂ * Real.cos θ⟩)) (wedgeNormal θ)
      = -l * (D.u₁ * Real.cos θ - q₂) := by
    simp only [dot, wedgeNormal, neg_re, neg_im, re_ofReal_mul, im_ofReal_mul]
    linear_combination (l * q₂) * hsc
  have e2 : dot (-((l : ℂ) * ⟨q₂ * Real.sin θ, D.u₁ - q₂ * Real.cos θ⟩)) (wedgeDir θ)
      = -l * (D.u₁ * Real.sin θ) := by
    simp only [dot, wedgeDir, neg_re, neg_im, re_ofReal_mul, im_ofReal_mul]; ring
  rw [e1, e2, mul_div_mul_left _ _ (neg_ne_zero.2 hl)]

/-- **A uniform Lipschitz constant for the shock graphs.** -/
theorem slope_bound (cited : Cited.Near) (D : Data) {σ : ℝ} (hσ : 0 < σ) (hσ' : D.θd + σ < Real.pi / 2) :
    ∃ K : NNReal, ∀ θ, D.θd + σ ≤ θ → θ < Real.pi / 2 → ∀ (R : Admissible D θ) (F : Flow)
      (g : ℝ → ℝ), Shape R F g → LipschitzOnWith K g (Icc (T₂ R) (T₁ R)) := by
  obtain ⟨B, hB, H⟩ := q₂_bound cited D
  have hs := (sin_ge hσ le_rfl hσ').1
  have hu := D.u₁_pos
  refine ⟨Real.toNNReal ((D.u₁ + B) / (D.u₁ * Real.sin σ)), fun θ h1 h2 R F g hg => ?_⟩
  have hθ : θ ∈ Ioo D.θd (Real.pi / 2) := ⟨by linarith, h2⟩
  have hs' := (sin_ge hσ h1 h2).2
  have hsθ := sin_pos_of hθ
  have hc := cos_pos_of hθ
  have hK : 0 ≤ (D.u₁ + B) / (D.u₁ * Real.sin σ) := by positivity
  have hden : (D.u₁ + B) / (D.u₁ * Real.sin θ) ≤ (D.u₁ + B) / (D.u₁ * Real.sin σ) := by gcongr
  have hopen : ∀ T ∈ Ioo (T₂ R) (T₁ R), |deriv g T| ≤ (D.u₁ + B) / (D.u₁ * Real.sin σ) := by
    intro T hT
    obtain ⟨h3, h4⟩ := hg.slope T hT
    rw [slope_S₁ hθ] at h3
    have hq := abs_le.1 (H θ hθ R)
    refine (abs_le.2 ⟨?_, ?_⟩).trans hden
    · refine le_trans ?_ h3
      rw [← neg_div]
      gcongr
      nlinarith
    · refine h4.trans ?_
      rw [div_le_div_iff₀ hsθ (by positivity)]
      nlinarith [Real.cos_le_one θ, mul_pos hu hsθ, mul_pos hB hsθ]
  have hcl : IsClosed {T | |deriv g T| ≤ (D.u₁ + B) / (D.u₁ * Real.sin σ)} :=
    isClosed_le (hg.smooth.continuous_deriv le_rfl).abs continuous_const
  refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => hg.smooth.differentiable (by norm_num) x) fun x hx => ?_
  rw [← closure_Ioo hg.lt.ne] at hx
  have := closure_minimal hopen hcl hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK]
  exact this

/-! ## The inputs -/

/-- `ExistenceAboveCriticalAngle`, from Proposition 17.1.1 and Corollary 8.2.14. -/
theorem existence_input (cited : Cited.Near) (existence : Cited.Existence) (D : Data) : ExistenceAboveCriticalAngle (Adm D) (θc D) := by
  intro θ h1 h2
  obtain ⟨R⟩ := existence D ⟨h1, h2⟩
  have hθ : θ ∈ Ioo D.θd (Real.pi / 2) := ⟨(θd_le_θc D (θd_mem cited.localTheory D).2).trans_lt h1, h2⟩
  obtain ⟨F, rfl, hF⟩ := exists_unfolds cited hθ R
  have h : Adm D F := ⟨hθ, R, hF⟩
  exact ⟨F, h, rfl, h.foot_pos⟩

/-- `GraphStructure`, from Corollary 8.2.14, (8.2.24), Theorem 7.1.1 (i), (ii) and Lemma 7.5.9. -/
theorem graph_input (cited : Cited.Near) (D : Data) : GraphStructure (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  by_cases hσ' : D.θd + σ < Real.pi / 2
  swap
  · exact ⟨m, hm, 0, fun F _ hr => absurd (hr.1.trans_lt hr.2.1) hσ'⟩
  obtain ⟨K, HK⟩ := slope_bound cited D hσ hσ'
  refine ⟨m, hm, K, fun F hF hr => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have h1 := Hm _ hr.1 hr.2.1 R
  have hT : -(F.foot * Real.cos F.θ) = T₂ R := by rw [hR.foot, T₂_eq]; ring
  rw [GraphAt, hT]
  refine ⟨fun T h2 h3 => ?_, ?_, ?_⟩
  · rw [hg.eq T ⟨h2.le, h3.trans_le h1⟩]
    exact hg.above T ⟨h2, h3.trans_le h1⟩
  · rw [hg.eq _ ⟨le_rfl, hg.lt⟩, hg.start, hR.foot]; ring
  · intro a ha b hb
    rw [hg.eq a ⟨ha.1, ha.2.trans_le h1⟩, hg.eq b ⟨hb.1, hb.2.trans_le h1⟩]
    exact HK _ hr.1 hr.2.1 R F g hg ⟨ha.1, (ha.2.trans_le h1).le⟩ ⟨hb.1, (hb.2.trans_le h1).le⟩

/-- `FootTendsToVertex`, from Corollary 9.3.2. -/
theorem foot_input (cited : Cited.Near) (shock_above_axis : Cited.ShockAboveAxis) (D : Data) : FootTendsToVertex (Adm D) D.θd := by
  intro σ hσ ε hε
  obtain ⟨μ, hμ, H⟩ := shock_above_axis D
  have hc : 0 < Real.sqrt D.c₁sq := Real.sqrt_pos.2 D.c₁sq_pos
  refine ⟨min (Real.sqrt D.c₁sq / 2) (ε / (1 + 1 / μ)), by positivity, fun F hF hr hf => ?_⟩
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have h0 : (0 : ℝ) ∈ Ioo (T₂ R) (T₁ R) := ⟨T₂_neg hθ R, hm.trans_le (Hm _ hr.1 hr.2.1 R)⟩
  rw [hg.eq 0 ⟨h0.1.le, h0.2⟩] at hf
  have hg0 : 0 < g 0 := (le_max_left _ _).trans_lt (hg.above 0 h0)
  have hmem : pt F.θ 0 (g 0) ∈ R.Γshock := (hg.mem _).2 (by rw [dir_pt, nor_pt]; exact ⟨h0, rfl⟩)
  have hsin := sin_pos_of hθ
  have hcos := cos_pos_of hθ
  have hre : (pt F.θ 0 (g 0)).re = -(g 0 * Real.sin F.θ) := by simp [pt]
  have him : (pt F.θ 0 (g 0)).im = g 0 * Real.cos F.θ := by simp [pt]
  have h1 := H _ hθ R _ hmem (by rw [hre]; exact neg_nonpos.2 (by positivity))
  rw [hre, him] at h1
  have h2 : g 0 * Real.cos F.θ ≤ g 0 := mul_le_of_le_one_right hg0.le (Real.cos_le_one _)
  have h3 : g 0 * Real.sin F.θ ≤ g 0 := mul_le_of_le_one_right hg0.le (Real.sin_le_one _)
  obtain ⟨hf1, hf2⟩ := lt_min_iff.1 hf
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + 1 / μ)] at hf2
  rcases min_le_iff.1 h1 with h4 | h4
  · exact absurd (h4.trans h2) (not_le.2 hf1)
  · have h5 : -(g 0 * Real.sin F.θ) - R.P₂.re ≤ g 0 / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have h6 : g 0 * (1 + 1 / μ) = g 0 + g 0 / μ := by ring
    rw [hR.foot]; linarith

/-- Points of the shock set of `F` near the vertex, folded up, are on `Γshock`. -/
theorem fold_mem_shock (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}
    (hg : Shape R F g) {x : ℂ}
    (h1 : dot (wedgeDir θ) (fold x) ∈ Ioo (T₂ R) (T₁ R))
    (h2 : dot (wedgeNormal θ) (fold x) = F.f (dot (wedgeDir θ) (fold x))) :
    fold x ∈ R.Γshock := by
  rw [hg.eq _ ⟨h1.1.le, h1.2⟩] at h2
  exact (hg.mem _).2 ⟨h1, h2⟩

/-- `ShockTrace`, from `ϕ = ϕ₁` on the shock and Lemma 7.5.9. -/
theorem trace_input (cited : Cited.Near) (D : Data) : ShockTrace D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  refine ⟨m, hm, fun F hF hr x hx hxm => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  obtain ⟨h1, h2⟩ := hx
  have hT : -(F.foot * Real.cos F.θ) = T₂ R := by rw [hR.foot, T₂_eq]; ring
  rw [hT, coordT_eq] at h1
  rw [coordS_eq, coordT_eq] at h2
  have h3 := (le_abs_self _).trans (abs_dot_dir_le F.θ (fold x))
  rw [norm_fold] at h3
  have hs := fold_mem_shock hθ hg ⟨h1, (h3.trans_lt hxm).trans_le (Hm _ hr.1 hr.2.1 R)⟩ h2
  rw [hR.potential x, R.shock_eq _ hs, Complex.sq_norm]
  simp only [Data.φ₁, normSq_apply, fold, zero_re, zero_im, abs_mul_abs_self]
  ring

end CriticalAngle
