import WedgeShock.Polar
import DetachedShock.Shock

/-! # The steady detachment angle is one number

`WedgeShock.thetaS γ u` is the supremum of the flow angles over the *subsonic* part of the shock
polar; `DetachedShock.Data.θs` is the supremum over the whole polar. They are equal: on the
supersonic part the flow angle decreases as the speed grows. -/

open Set Filter Topology Complex

namespace WedgeShock

variable {γ u : ℝ}

/-- The critical speed: `c⋆² = c²(c⋆)`. -/
noncomputable def critSpeed (γ u : ℝ) : ℝ := Real.sqrt ((2 + (γ - 1) * u ^ 2) / (γ + 1))

theorem critSpeed_sq (hγ : 1 < γ) : critSpeed γ u ^ 2 = (2 + (γ - 1) * u ^ 2) / (γ + 1) := by
  refine Real.sq_sqrt (div_nonneg ?_ (by linarith))
  have := mul_nonneg (sub_pos.2 hγ).le (sq_nonneg u)
  linarith

theorem critSpeed_pos (hγ : 1 < γ) : 0 < critSpeed γ u := by
  refine Real.sqrt_pos.2 (div_pos ?_ (by linarith))
  have := mul_nonneg (sub_pos.2 hγ).le (sq_nonneg u)
  linarith

theorem subsonic_iff (hγ : 1 < γ) {s : ℝ} (h0 : 0 ≤ s) : Subsonic γ u s ↔ s < critSpeed γ u := by
  rw [← abs_of_nonneg h0, ← abs_of_pos (critSpeed_pos (u := u) hγ), ← sq_lt_sq,
    critSpeed_sq hγ, lt_div_iff₀ (by linarith), Subsonic, soundSq, sq_abs]
  constructor <;> intro h <;> linarith

theorem soundSq_pos_of_le (hγ : 1 < γ) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ u) : 0 < soundSq γ u s := by
  have h1 : s ^ 2 ≤ u ^ 2 := by gcongr
  have := mul_nonneg (half_pos (sub_pos.2 hγ)).le (sub_nonneg.2 h1)
  unfold soundSq; linarith

theorem dens_self : dens γ u u = 1 := by simp [dens, soundSq]

/-- The mass flux `ρ(s)s` decreases at supersonic speeds. -/
theorem flux_anti (hγ : 1 < γ) {s t : ℝ} (hs : critSpeed γ u ≤ s) (hst : s ≤ t) (ht : t ≤ u) :
    dens γ u t * t ≤ dens γ u s * s := by
  have hc := critSpeed_pos (u := u) hγ
  have hsub : ∀ x ∈ Icc s t, 0 < x ∧ 0 < soundSq γ u x ∧ soundSq γ u x ≤ x ^ 2 := fun x hx => by
    have h0 : 0 < x := hc.trans_le (hs.trans hx.1)
    refine ⟨h0, soundSq_pos_of_le hγ h0.le (hx.2.trans ht), ?_⟩
    have := (subsonic_iff (u := u) hγ h0.le).not.2 (not_lt.2 (hs.trans hx.1))
    exact not_lt.1 this
  have hderiv : ∀ x ∈ Icc s t, HasDerivAt
      (fun x => 1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x)
      (1 / (γ - 1) * ((-(γ - 1) * x) / soundSq γ u x) + 1 / x) x := by
    intro x hx
    obtain ⟨hx0, hxs, -⟩ := hsub x hx
    have h1 : HasDerivAt (soundSq γ u) (-(γ - 1) * x) x := by
      unfold soundSq
      have := ((((hasDerivAt_pow 2 x).const_sub (u ^ 2)).const_mul ((γ - 1) / 2)).const_add 1)
      convert this using 1
      simp
      ring
    have := ((h1.log hxs.ne').const_mul (1 / (γ - 1))).add (Real.hasDerivAt_log hx0.ne')
    exact this.congr_deriv (by ring)
  have hanti : AntitoneOn (fun x => 1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x)
      (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    obtain ⟨hx0, hxs, hxc⟩ := hsub x hx'
    rw [(hderiv x hx').deriv]
    have hg : γ - 1 ≠ 0 := by linarith
    have : 1 / (γ - 1) * ((-(γ - 1) * x) / soundSq γ u x) + 1 / x
        = (soundSq γ u x - x ^ 2) / (soundSq γ u x * x) := by
      field_simp
      ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxc) (by positivity)
  have hlog := hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  obtain ⟨hs0, hs1, -⟩ := hsub s (left_mem_Icc.2 hst)
  obtain ⟨ht0, ht1, -⟩ := hsub t (right_mem_Icc.2 hst)
  have hrew : ∀ x, 0 < x → 0 < soundSq γ u x →
      1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x = Real.log (dens γ u x * x) := by
    intro x hx hxs
    rw [dens, Real.log_mul (Real.rpow_pos_of_pos hxs _).ne' hx.ne', Real.log_rpow hxs]
  simp only [hrew s hs0 hs1, hrew t ht0 ht1] at hlog
  exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ht1 _) ht0)
    (mul_pos (Real.rpow_pos_of_pos hs1 _) hs0)).1 hlog

/-- `X(s)/s`, the cosine of the flow angle, increases with the speed at supersonic speeds. -/
theorem polarX_ratio_mono (hγ : 1 < γ) (hu : 1 < u) {s t : ℝ} (hs : critSpeed γ u ≤ s)
    (hst : s ≤ t) (ht : t ≤ u) : polarX γ u s * t ≤ polarX γ u t * s := by
  have hs0 : 0 < s := (critSpeed_pos hγ).trans_le hs
  have ht0 := hs0.trans_le hst
  have hm := flux_anti hγ hs hst ht
  have hn : u ≤ dens γ u t * t := by simpa [dens_self] using flux_anti hγ (hs.trans hst) ht le_rfl
  have hds : 0 < dens γ u s := Real.rpow_pos_of_pos (soundSq_pos_of_le hγ hs0.le (hst.trans ht)) _
  have hdt : 0 < dens γ u t := Real.rpow_pos_of_pos (soundSq_pos_of_le hγ ht0.le ht) _
  unfold polarX
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set a := dens γ u s
  set b := dens γ u t
  have h1 : 0 ≤ (t - s) * ((b * t) * (a * s) - u ^ 2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul hn (hn.trans hm) (by linarith) (by positivity)]
  have h2 : 0 ≤ (a * s - b * t) * (u ^ 2 - s * t) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul (hst.trans ht) ht ht0.le (by linarith)]
  have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ u) (add_nonneg h1 h2)
  linear_combination h3

theorem thetaS_le_pi : thetaS γ u ≤ Real.pi :=
  Real.sSup_le (by rintro _ ⟨p, -, rfl⟩; exact abs_arg_le_pi p) Real.pi_pos.le

/-- On the subsonic polar the cosine of the flow angle is at least `cos θ_s`. -/
theorem cos_thetaS_le (hγ : 1 < γ) (hu : 1 < u) {r : ℝ} (h0 : 0 < r) (hr : Subsonic γ u r) :
    r * Real.cos (thetaS γ u) ≤ polarX γ u r := by
  rcases le_total r (polarX γ u r) with h | h
  · nlinarith [Real.cos_le_one (thetaS γ u)]
  have hX := polarX_pos hγ hu h0.le hr
  have h1 : polarX γ u r / r ≤ 1 := (div_le_one h0).2 h
  have h2 : 0 < polarX γ u r / r := div_pos hX h0
  set α := Real.arccos (polarX γ u r / r) with hα
  have hcos : Real.cos α = polarX γ u r / r := Real.cos_arccos (by linarith) h1
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi _
  have harg : arg (r * (Real.cos α + Real.sin α * I : ℂ)) = α := by
    simpa using Complex.arg_mul_cos_add_sin_mul_I h0 ⟨by linarith [Real.pi_pos], hαπ⟩
  have hnorm : ‖(r * (Real.cos α + Real.sin α * I) : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, ofReal_cos, ofReal_sin,
      Complex.norm_cos_add_sin_mul_I, mul_one]
  have hmem : (r * (Real.cos α + Real.sin α * I) : ℂ) ∈ polarA γ u := by
    rw [mem_polarA_iff hγ hu (by rwa [hnorm]), hnorm, re_ofReal_mul]
    simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
    rw [hcos]; field_simp; ring
  have hle := abs_arg_le_thetaS hmem
  rw [harg, abs_of_nonneg hα0] at hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi hα0 thetaS_le_pi hle
  rw [hcos, le_div_iff₀ h0] at this
  linarith

theorem continuousOn_polarX (hγ : 1 < γ) (hu : 1 < u) : ContinuousOn (polarX γ u) (Icc 0 u) := by
  have h1 : ContinuousOn (dens γ u) (Icc 0 u) := by
    unfold dens
    refine ContinuousOn.rpow_const (by unfold soundSq; fun_prop) fun s hs =>
      Or.inl (soundSq_pos_of_le hγ hs.1 hs.2).ne'
  unfold polarX
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  have : 0 < dens γ u s := Real.rpow_pos_of_pos (soundSq_pos_of_le hγ hs.1 hs.2) _
  positivity

theorem critSpeed_lt (hγ : 1 < γ) (hu : 1 < u) : critSpeed γ u < u := by
  by_contra h
  have h1 := (subsonic_iff (u := u) hγ (critSpeed_pos (u := u) hγ).le).not.2 (lt_irrefl _)
  rcases (not_lt.1 h).lt_or_eq with h2 | h2
  · exact lt_irrefl _ (((subsonic_iff hγ (by linarith)).2 h2).lt hγ hu)
  · rw [← h2] at h1
    apply h1; exfalso
    have := critSpeed_sq (u := u) hγ
    rw [← h2, eq_div_iff (by linarith)] at this
    nlinarith

/-- The bound of `cos_thetaS_le` holds on the whole polar. -/
theorem cos_thetaS_le' (hγ : 1 < γ) (hu : 1 < u) {t : ℝ} (h0 : 0 < t) (ht : t ≤ u) :
    t * Real.cos (thetaS γ u) ≤ polarX γ u t := by
  rcases lt_or_ge t (critSpeed γ u) with h | h
  · exact cos_thetaS_le hγ hu h0 ((subsonic_iff hγ h0.le).2 h)
  have hc := critSpeed_pos (u := u) hγ
  have hcu := critSpeed_lt hγ hu
  set c := critSpeed γ u
  have hlim : c * Real.cos (thetaS γ u) ≤ polarX γ u c := by
    have hne : (𝓝[Ioo 0 c] c).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hc.ne]
      exact right_mem_Icc.2 hc.le
    have h1 : Tendsto (polarX γ u) (𝓝[Ioo 0 c] c) (𝓝 (polarX γ u c)) :=
      ((continuousOn_polarX hγ hu) c ⟨hc.le, hcu.le⟩).mono
        fun x hx => ⟨hx.1.le, (hx.2.trans hcu).le⟩
    have h2 : Tendsto (fun r => r * Real.cos (thetaS γ u)) (𝓝[Ioo 0 c] c)
        (𝓝 (c * Real.cos (thetaS γ u))) :=
      (by fun_prop : Continuous fun r : ℝ => r * Real.cos (thetaS γ u)).continuousAt.mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h2 h1 (eventually_nhdsWithin_of_forall fun r hr =>
      cos_thetaS_le hγ hu hr.1 ((subsonic_iff hγ hr.1.le).2 hr.2))
  have h3 := polarX_ratio_mono hγ hu le_rfl h ht
  have h4 := mul_le_mul_of_nonneg_right hlim h0.le
  exact le_of_mul_le_mul_right (by linarith : t * Real.cos (thetaS γ u) * c ≤ polarX γ u t * c) hc

end WedgeShock

namespace DetachedShock.Data

variable (D : Data)

theorem c₁sq_eq_one (h1 : D.ρ₁ = 1) : D.c₁sq = 1 := by rw [c₁sq, h1, Real.one_rpow]

theorem polarX_eq (h1 : D.ρ₁ = 1) (s : ℝ) : D.polarX s = WedgeShock.polarX D.γ D.u₁ s := by
  simp only [polarX, WedgeShock.polarX, WedgeShock.dens, WedgeShock.soundSq, D.c₁sq_eq_one h1, h1,
    one_mul]

theorem θs_nonneg : 0 ≤ D.θs := Real.sSup_nonneg fun _ h => h.1.1

/-- **`θ_s` is one number**: the supremum over the whole polar is the supremum over its subsonic
part. (`ρ₁ = 1` gives `c₁ = 1` in the units of `Data`.) -/
theorem θs_eq_thetaS (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) : D.θs = WedgeShock.thetaS D.γ D.u₁ := by
  have hγ := D.one_lt_γ
  apply le_antisymm
  · refine Real.sSup_le ?_ WedgeShock.thetaS_nonneg
    rintro θ ⟨⟨h0, hπ⟩, s, hs0, hs⟩
    have hsu := D.polar_lt hs
    rw [D.shock_polar_iff hs0.le hsu, D.polarX_eq h1] at hs
    have h := WedgeShock.cos_thetaS_le' hγ hu hs0 hsu.le
    rw [← hs] at h
    by_contra hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi WedgeShock.thetaS_nonneg
      (by linarith [Real.pi_pos]) (not_le.1 hlt)
    exact absurd (le_of_mul_le_mul_left h hs0) (not_le.2 this)
  · refine Real.sSup_le ?_ D.θs_nonneg
    rintro _ ⟨q, hq, rfl⟩
    have hre := WedgeShock.re_pos_of_mem_polarA hγ hu hq
    have hq0 : q ≠ 0 := fun h => by simp [h] at hre
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    refine le_csSup D.turnAngles_bdd ⟨⟨abs_nonneg _, abs_arg_le_pi_div_two_iff.2 hre.le⟩, ‖q‖, hn, ?_⟩
    rw [D.shock_polar_iff hn.le (hq.1.lt hγ hu), D.polarX_eq h1, Real.cos_abs,
      Complex.cos_arg hq0, ← (WedgeShock.mem_polarA_iff hγ hu hq.1).1 hq]
    field_simp

end DetachedShock.Data
