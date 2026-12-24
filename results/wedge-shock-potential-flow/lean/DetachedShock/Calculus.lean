import DetachedShock.Basic

/-! # Tangent directions, half-discs and the second-order condition at a minimum -/

open Set Filter Topology Complex

namespace DetachedShock

/-- Points `y n → x`, `y n ≠ x`, of `S` have, along a subsequence, a limiting direction. -/
theorem exists_direction {S : Set ℂ} {x : ℂ} {y : ℕ → ℂ} (hyS : ∀ n, y n ∈ S)
    (hy : Tendsto y atTop (𝓝 x)) (hne' : ∀ n, y n ≠ x) :
    ∃ e : ℂ, e ≠ 0 ∧ e ∈ posTangentConeAt S x ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => (‖y (k n) - x‖⁻¹ : ℝ) • (y (k n) - x)) atTop (𝓝 e) := by
  have hne : ∀ n, y n - x ≠ 0 := fun n => sub_ne_zero.2 (hne' n)
  have hpos : ∀ n, 0 < ‖y n - x‖ := fun n => norm_pos_iff.2 (hne n)
  let e : ℕ → ℂ := fun n => (‖y n - x‖₊⁻¹ : NNReal) • (y n - x)
  have he : ∀ n, e n ∈ Metric.sphere (0 : ℂ) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm]
    simp only [e, NNReal.smul_def, norm_smul, NNReal.coe_inv, coe_nnnorm, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hpos n).ne'
  obtain ⟨e', he', k, hk, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq he
  refine ⟨e', ?_, ?_, k, hk, ?_⟩
  · rintro rfl
    simp at he'
  · refine mem_tangentConeAt_of_seq atTop (fun n => (‖y (k n) - x‖₊⁻¹ : NNReal))
      (fun n => y (k n) - x) ?_ ?_ hlim
    · have := (hy.comp hk.tendsto_atTop).sub_const x
      simpa using this
    · exact Eventually.of_forall fun n => by simpa using hyS (k n)
  · refine hlim.congr fun n => ?_
    simp [e, NNReal.smul_def]

/-- **First-order condition with gradients from inside.** `G` is continuous on the closure of `Ω`, its
gradient `W` in `Ω` extends continuously, and `G` is minimal at `x`. Then `W(x) · e ≥ 0` for every
direction `e` that points into `Ω`. -/
theorem dir_nonneg {Ω : Set ℂ} {G : ℂ → ℝ} {W : ℂ → ℂ} {x e : ℂ}
    (hG : ContinuousOn G (closure Ω)) (hd : ∀ y ∈ Ω, HasFDerivAt G (dotL (W y)) y)
    (hW : ContinuousOn W (closure Ω)) (hx : x ∈ closure Ω)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ Ω) (hmin : ∀ y ∈ closure Ω, G x ≤ G y) :
    0 ≤ dot (W x) e := by
  by_contra hneg
  push Not at hneg
  have hline : Continuous fun t : ℝ => x + t • e := by fun_prop
  have hl0 : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
    have h := (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have hdc : ContinuousOn (fun y => dot (W y) e) (closure Ω) := by
    unfold dot
    exact ((continuous_re.comp_continuousOn hW).mul_const _).add
      ((continuous_im.comp_continuousOn hW).mul_const _)
  have hlim : Tendsto (fun t : ℝ => dot (W (x + t • e)) e) (𝓝[>] 0) (𝓝 (dot (W x) e)) :=
    (hdc x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl0, he.mono fun t ht => subset_closure ht⟩)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (he.and (hlim.eventually_lt_const hneg))
  have hδ0 : (0 : ℝ) < δ := hδ
  have hin : ∀ t ∈ Icc 0 (δ / 2), x + t • e ∈ closure Ω := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using hx
    · exact subset_closure (hsub ⟨h, by linarith [ht.2]⟩).1
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => G (x + t • e))
    (fun t => dot (W (x + t • e)) e) (half_pos hδ0)
    (hG.comp hline.continuousOn hin) (fun t ht => by
      have h1 := hd _ (hsub ⟨ht.1, by linarith [ht.2]⟩).1
      have h2 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add x
      have h3 := h1.comp_hasDerivAt t h2
      rw [dotL_apply] at h3
      exact h3)
  have h1 := (hsub ⟨hc.1, by linarith [hc.2]⟩).2
  have h2 := hmin _ (hin (δ / 2) ⟨by linarith, le_rfl⟩)
  rw [hc'] at h1
  simp only [zero_smul, add_zero, sub_zero] at h1
  exact absurd h1 (not_lt.2 (div_nonneg (by linarith) (by linarith)))

/-- Mean value theorem on a segment whose interior is in `Ω`. -/
theorem mvt_segment {Ω : Set ℂ} {w : ℂ → ℝ} {W : ℂ → ℂ} {y e : ℂ} {T : ℝ} (hT : 0 < T)
    (hw : ContinuousOn w (closure Ω)) (hd : ∀ y ∈ Ω, HasFDerivAt w (dotL (W y)) y)
    (hin : ∀ r ∈ Ioo 0 T, y + r • e ∈ Ω) :
    ∃ c ∈ Ioo 0 T, w (y + T • e) - w y = T * dot (W (y + c • e)) e := by
  have hline : Continuous fun t : ℝ => y + t • e := by fun_prop
  have hcl : ∀ r ∈ Icc 0 T, y + r • e ∈ closure Ω := by
    intro r hr
    rw [← closure_Ioo hT.ne] at hr
    exact map_mem_closure (f := fun t : ℝ => y + t • e) hline hr hin
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => w (y + t • e))
    (fun t => dot (W (y + t • e)) e) hT (hw.comp hline.continuousOn hcl) (fun t ht => by
      have h2 : HasDerivAt (fun t : ℝ => y + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add y
      have h3 := (hd _ (hin t ht)).comp_hasDerivAt t h2
      rw [dotL_apply] at h3
      exact h3)
  refine ⟨c, hc, ?_⟩
  rw [hc']
  simp only [zero_smul, add_zero, sub_zero]
  field_simp

/-- **A boundary curve that is a graph over its tangent.** `x` is on the boundary, `Ω` contains the
points `S > f(T)` near `x` (`T`, `S` the coordinates along unit vectors `τ`, `n`), `f(0) = f'(0) = 0`, and `w` vanishes on
the graph. If `w` is continuous on the closure and its gradient `W` extends continuously from inside, then
`W(x) · τ = 0`. -/
theorem tangential_eq_zero {Ω : Set ℂ} {w : ℂ → ℝ} {W : ℂ → ℂ} {x τ n : ℂ} {f : ℝ → ℝ}
    (hw : ContinuousOn w (closure Ω)) (hd : ∀ y ∈ Ω, HasFDerivAt w (dotL (W y)) y)
    (hW : ContinuousOn W (closure Ω)) (hx : x ∈ closure Ω)
    (hf0 : f 0 = 0) (hf : HasDerivAt f 0 0)
    (hΩ : ∀ᶠ p : ℝ × ℝ in 𝓝 0, f p.1 < p.2 → x + (p.1 • τ + p.2 • n) ∈ Ω)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), x + (t • τ + f t • n) ∈ closure Ω ∧ w (x + (t • τ + f t • n)) = 0) :
    dot (W x) τ = 0 := by
  have hslope : Tendsto (fun t : ℝ => f t / t) (𝓝[>] 0) (𝓝 0) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left (nhdsGT_le_nhdsNE 0)
    simpa [hf0, div_eq_inv_mul] using this
  have hx0 : w x = 0 := by simpa [hf0] using hzero.self_of_nhds.2
  -- the mean value theorem from `x` along `τ + n`, and from the curve along `n`, to the same point
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c : ℝ × ℝ,
      (0 < c.1 ∧ c.1 < t ∧ f t < c.2 ∧ c.2 < t) ∧ x + (c.1 • τ + c.1 • n) ∈ Ω ∧
      x + (t • τ + c.2 • n) ∈ Ω ∧ dot (W (x + (c.1 • τ + c.1 • n))) (τ + n)
        = (1 - f t / t) * dot (W (x + (t • τ + c.2 • n))) n := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hΩ
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
    have hfs : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t / t| < 1 := by
      have := hslope.abs
      rw [abs_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hfs.and hI)
    have hδ0 : (0 : ℝ) < δ := hδ
    filter_upwards [Ioo_mem_nhdsGT hδ0, hzero.filter_mono nhdsWithin_le_nhds] with t ht hz
    have hprop : ∀ s ∈ Ioo 0 δ, |f s| < s ∧ s < r := by
      intro s hs
      obtain ⟨h1, h2⟩ := hδ' hs
      rw [abs_div, abs_of_pos hs.1, div_lt_one hs.1] at h1
      exact ⟨h1, h2.2⟩
    have hmem : ∀ s ∈ Ioo 0 δ, ∀ v, f s < v → v ≤ s → x + (s • τ + v • n) ∈ Ω := by
      intro s hs v h1 h2
      obtain ⟨h3, h4⟩ := hprop s hs
      refine hball (s, v) ?_ h1
      have h5 := (abs_lt.1 h3).1
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      constructor
      · rw [abs_of_pos hs.1]; exact h4
      · rw [abs_lt]; constructor <;> linarith
    have hft := (hprop t ht).1
    have hft' := (abs_lt.1 hft).2
    obtain ⟨a, ha, ha'⟩ := mvt_segment (y := x) (e := τ + n) ht.1 hw hd (fun s hs => by
      rw [smul_add]
      have hs' : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
      exact hmem s hs' s (abs_lt.1 (hprop s hs').1).2 le_rfl)
    have e1 : ∀ b : ℝ, x + (t • τ + f t • n) + b • n = x + (t • τ + (f t + b) • n) := by
      intro b; rw [add_smul]; ring
    obtain ⟨b, hb, hb'⟩ := mvt_segment (y := x + (t • τ + f t • n)) (e := n) (sub_pos.2 hft')
      hw hd (fun s hs => by
        rw [e1]
        exact hmem t ht _ (by linarith [hs.1]) (by linarith [hs.2]))
    rw [e1] at hb'
    rw [e1, hz.2, sub_zero, add_sub_cancel] at hb'
    rw [hx0, sub_zero, smul_add, smul_add] at ha'
    have ha0 : a ∈ Ioo 0 δ := ⟨ha.1, ha.2.trans ht.2⟩
    refine ⟨(a, f t + b), ⟨ha.1, ha.2, by linarith [hb.1], by linarith [hb.2]⟩,
      hmem a ha0 a (abs_lt.1 (hprop a ha0).1).2 le_rfl,
      hmem t ht _ (by linarith [hb.1]) (by linarith [hb.2]), ?_⟩
    have h6 := ha'.symm.trans hb'
    have ht0 := ht.1.ne'
    simp only
    field_simp
    linarith
  obtain ⟨c, hc⟩ := key.choice
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hft : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have := hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hf0] at this
  have hc1 : Tendsto (fun t => (c t).1) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid
      (hc.mono fun t h => h.1.1.le) (hc.mono fun t h => h.1.2.1.le)
  have hc2 : Tendsto (fun t => (c t).2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hft hid
      (hc.mono fun t h => h.1.2.2.1.le) (hc.mono fun t h => h.1.2.2.2.le)
  have hWc : ∀ e, ContinuousWithinAt (fun y => dot (W y) e) (closure Ω) x := by
    intro e
    unfold dot
    exact ((continuous_re.continuousAt.comp_continuousWithinAt (hW x hx)).mul_const _).add
      ((continuous_im.continuousAt.comp_continuousWithinAt (hW x hx)).mul_const _)
  have hp1 : Tendsto (fun t => x + ((c t).1 • τ + (c t).1 • n)) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((hc1.smul_const τ).add (hc1.smul_const n)).const_add x
  have hp2 : Tendsto (fun t : ℝ => x + (t • τ + (c t).2 • n)) (𝓝[>] 0) (𝓝 x) := by
    have := ((hid.smul_const τ).add (hc2.smul_const n)).const_add x
    simpa only [zero_smul, add_zero] using this
  have l1 := (hWc (τ + n)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hp1, hc.mono fun t h => subset_closure h.2.1⟩)
  have l2 := (hslope.const_sub 1).mul ((hWc n).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hp2, hc.mono fun t h => subset_closure h.2.2.1⟩))
  have h := tendsto_nhds_unique (l1.congr' (hc.mono fun t h => h.2.2.2)) l2
  rw [sub_zero, one_mul] at h
  have e2 : dot (W x) (τ + n) = dot (W x) τ + dot (W x) n := by
    simp only [dot, add_re, add_im]; ring
  linarith

/-- If `S` lies in the half plane `a · (y - x) ≥ 0`, so do its limiting directions. -/
theorem dot_nonneg_of_direction {S : Set ℂ} {x e a : ℂ} (he : e ∈ posTangentConeAt S x)
    (h : ∀ y ∈ S, dot a x ≤ dot a y) : 0 ≤ dot a e := by
  have h1 : HasFDerivWithinAt (fun y => dotL a y) (dotL a) S x := (dotL a).hasFDerivWithinAt
  have := IsLocalMinOn.hasFDerivWithinAt_nonneg (f := fun y => dotL a y)
    (eventually_nhdsWithin_of_forall fun y hy => by simpa using h y hy) h1 he
  simpa using this

/-- **One-sidedness.** `Ω` is open and contained in a convex set `K`, `x` is in its closure, and near `x` the
boundary of `Ω` does not meet `K`. Then `Ω` and `K` coincide near `x`. -/
theorem mem_of_convex {Ω K : Set ℂ} (hO : IsOpen Ω) (hK : Convex ℝ K) (hsub : Ω ⊆ K) {x : ℂ}
    (hx : x ∈ closure Ω) (hfr : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∉ K) :
    ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hfr
  have h : Metric.ball x r ∩ K ⊆ Ω := by
    refine IsPreconnected.subset_left_of_subset_union hO isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ?_ ((convex_ball x r).inter hK).isPreconnected
    · intro y hy
      by_cases h : y ∈ closure Ω
      · left
        by_contra hyO
        exact hball y hy.1 (by rw [hO.frontier_eq]; exact ⟨h, hyO⟩) hy.2
      · exact Or.inr h
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self hr)
      exact ⟨y, ⟨hy1, hsub hy2⟩, hy2⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy hyK using h ⟨hy, hyK⟩

theorem line_tendsto (x e : ℂ) : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
  have hline : Continuous fun t : ℝ => x + t • e := by fun_prop
  have h := (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using h

theorem convex_halfPlane (n : ℂ) (c : ℝ) : Convex ℝ {y | c < dot n y} := by
  have : {y | c < dot n y} = {y | c < dotL n y} := by simp
  rw [this]
  exact convex_halfSpace_gt (dotL n).isLinear _

/-- **At a straight wall.** `Ω` lies in the open half plane `n · y > n · x`, and near `x` its boundary
lies on the line `n · y = n · x`. Then the normal `n` points into `Ω`. -/
theorem normal_into {Ω : Set ℂ} (hO : IsOpen Ω) {x n : ℂ} (hn : normSq n = 1)
    (hx : x ∈ closure Ω) (hside : ∀ y ∈ Ω, dot n x < dot n y)
    (hfr : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → dot n y = dot n x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • n ∈ Ω := by
  have h := mem_of_convex hO (convex_halfPlane n (dot n x)) hside hx
    (hfr.mono fun y hy hyf hyK => (ne_of_gt hyK) (hy hyf))
  filter_upwards [(line_tendsto x n).eventually h, self_mem_nhdsWithin] with t ht ht0
  refine ht ?_
  have ht0' : (0 : ℝ) < t := ht0
  have : dot n (x + t • n) = dot n x + t := by
    rw [normSq_apply] at hn
    simp only [dot, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
    linear_combination t * hn
  change dot n x < dot n (x + t • n)
  rw [this]
  linarith

/-- **Second-order necessary condition**, along one line and with an explicit quadratic
perturbation. -/
theorem second_deriv_nonneg {φ : ℂ → ℝ} {x e : ℂ} (hφ : ContDiffAt ℝ 2 φ x) (B C : ℝ)
    (hmin : IsLocalMin (fun t : ℝ => φ (x + t • e) + B * t + C * t ^ 2) 0) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) x e e + 2 * C := by
  set g := fun t : ℝ => φ (x + t • e) + B * t + C * t ^ 2 with hg
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have hcont : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    have := (hline 0).continuousAt.tendsto
    simpa using this
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ φ (x + t • e) e + B + 2 * C * t) t := by
    filter_upwards [hcont.eventually hev] with t ht
    have h1 := ht.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (h1.add ((hasDerivAt_id t).const_mul B)).add ((hasDerivAt_pow 2 t).const_mul C)
    exact h2.congr_deriv (by simp; ring)
  have hderiv : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ φ (x + t • e) e + B + 2 * C * t :=
    hd1.mono fun t ht => ht.deriv
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • e) e + B + 2 * C * t)
      (fderiv ℝ (fderiv ℝ φ) x e e + 2 * C) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (x + (0 : ℝ) • e) := by
      simpa using hdd.hasFDerivAt
    have h1 := h0.comp_hasDerivAt (0 : ℝ) (hline 0)
    have h2 := (h1.clm_apply (hasDerivAt_const (0 : ℝ) e)).add_const B
    have h3 := h2.add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * C))
    exact h3.congr_deriv (by simp)
  have hval : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ φ) x e e + 2 * C := by
    rw [hderiv.deriv_eq, hd2.deriv]
  by_contra hcon
  push Not at hcon
  have hmax : IsLocalMax g 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hval]; exact hcon) hmin.deriv_eq_zero
      hd1.self_of_nhds.continuousAt
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin, hmax] with t h1 h2
    exact le_antisymm h2 h1
  have : deriv (deriv g) 0 = 0 := by
    have h1 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
      have := hconst.deriv
      simpa using this
    rw [h1.deriv_eq]; simp
  rw [hval] at this
  linarith

end DetachedShock
