import MachBound.One

/-! # The contradiction for one flow, with a threshold `ε₀` that doesn't depend on the flow -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

variable {γ u δ cl Cm η R m₀ ε : ℝ} {F : Flow}

theorem bet_eq (x : ℂ) : bet m₀ ε R x = m₀ - ε * (1 - ‖x‖ ^ 2 / R ^ 2) := by
  rw [bet, Complex.sq_norm, normSq_apply]; ring

/-- `x₀` is a maximum point, over the closed upper region, of `M² + ε (1 - |x|²/R²)`, with value
`m₀`, and `M ≤ 1` there. The gradient at boundary points is the limit from the upper region. -/
structure IsMaxPt (γ u ε R m₀ : ℝ) (F : Flow) (x₀ : ℂ) : Prop where
  mem : x₀ ∈ closure (upperR F)
  lt : ‖x₀‖ < R
  le : ∀ y ∈ closure (upperR F), ‖y‖ ≤ R → ∀ p, Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 p) →
    ‖p‖ ^ 2 ≤ bet m₀ ε R y * pseudoSoundSq γ u ‖p‖ (F.φ y)
  eq : ∀ p, Tendsto (grad F.φ) (𝓝[upperR F] x₀) (𝓝 p) →
    ‖p‖ ^ 2 = bet m₀ ε R x₀ * pseudoSoundSq γ u ‖p‖ (F.φ x₀)
  bet_le : bet m₀ ε R x₀ ≤ 1
  le_bet : 1 - ε ≤ bet m₀ ε R x₀

/-- The maximum property for a local extension. -/
theorem IsMaxPt.ext (hm : IsMaxPt γ u ε R m₀ F x₀) (h : Local γ u δ cl Cm F) (hRδ : R < δ)
    {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g x₀) (he : ∀ᶠ y in 𝓝[upperR F] x₀, g y = F.φ y) :
    (∀ᶠ y in 𝓝 x₀, y ∈ closure (upperR F) → Phi γ u m₀ ε R g y ≤ 0 ∧ g y ≤ phi1 u y ∧
      g y = F.φ y ∧ Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 (grad g y))) ∧
    Phi γ u m₀ ε R g x₀ = 0 ∧ cl ≤ cs γ u g x₀ ∧ cs γ u g x₀ ≤ Cm ∧ g x₀ = F.φ x₀ ∧
      Tendsto (grad F.φ) (𝓝[upperR F] x₀) (𝓝 (grad g x₀)) := by
  have hd := (h.ext_data (hm.lt.trans hRδ) hg he).1
  obtain ⟨e1, e2⟩ := hd.self_of_nhds hm.mem
  obtain ⟨l1, l2, -, -⟩ := h.limit_props hm.mem (hm.lt.trans hRδ) e2
  refine ⟨?_, ?_, by rwa [cs, e1], by rwa [cs, e1], e1, e2⟩
  · filter_upwards [hd, continuous_norm.continuousAt.eventually (gt_mem_nhds hm.lt)] with y y1 y2 hy
    obtain ⟨e3, e4⟩ := y1 hy
    have := hm.le y hy y2.le _ e4
    obtain ⟨-, -, -, l4⟩ := h.limit_props hy (y2.trans hRδ) e4
    refine ⟨?_, e3 ▸ l4, e3, e4⟩
    rw [Phi, cs, e3]; linarith
  · have := hm.eq _ e2
    rw [Phi, cs, e1]; linarith

/-- Not at a point where the potential extends in `C³`: an interior point, the axis, the wedge. -/
theorem IsMaxPt.not_smooth (hm : IsMaxPt γ u ε R m₀ F x₀) (h : Local γ u δ cl Cm F) (hRδ : R < δ)
    (hR : 0 < R) (hε : 0 < ε) {g : ℂ → ℝ} (hg : ContDiffAt ℝ 3 g x₀)
    (he : ∀ᶠ y in 𝓝[upperR F] x₀, g y = F.φ y) {e₁ e₂ : ℂ} (hf : Frame e₁ e₂)
    (hp : D1 g e₂ x₀ = 0)
    (hl1 : ∀ᶠ s : ℝ in 𝓝 0, x₀ + s * e₁ ∈ closure (upperR F))
    (hl2 : ∀ᶠ s : ℝ in 𝓝[>] 0, x₀ + s * e₂ ∈ closure (upperR F))
    (hwall : (D2 g e₂ e₁ x₀ = 0 ∧ ip x₀ e₂ = 0) ∨
      ∀ᶠ s : ℝ in 𝓝 0, x₀ + s * e₂ ∈ closure (upperR F))
    (hno : ∀ s c2 β b1 b2 bb g11 g12 g22 T111 T122 : ℝ, ¬ SmoothMax (γ - 1) cl Cm
      (ε * (1 + 2 / R + 2 / R ^ 2)) s c2 β b1 b2 bb g11 g12 g22 T111 T122) : False := by
  have hx := hm.lt.trans hRδ
  have hg2 : ContDiffAt ℝ 2 g x₀ := hg.of_le (by norm_num)
  obtain ⟨m1, m2, m3, m4, -, -⟩ := hm.ext h hRδ hg2 he
  have hS : x₀ ∈ closure (upperR F ∩ Metric.ball 0 δ) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_ball hx, ← mem_closure_iff_nhdsWithin_neBot]
    exact hm.mem
  have L : ∀ v : ℂ, ∀ᶠ s : ℝ in 𝓝 0, x₀ + s * v ∈ closure (upperR F) →
      Phi γ u m₀ ε R g (x₀ + s * v) ≤ 0 := fun v =>
    (eventually_line m1 v).mono fun s hs hs2 => (hs hs2).1
  refine hno _ _ _ _ _ _ _ _ _ _ _ (smooth_point hf hg h.isOpen hS ?_ hR hε hm.lt.le hp m2 ?_ ?_ ?_
    m3 m4 hm.bet_le hm.le_bet)
  · rw [nhdsWithin_ball hx]; exact (h.ext_data hx hg2 he).2
  · filter_upwards [L e₁, hl1] with s a b using a b
  · filter_upwards [(L e₂).filter_mono nhdsWithin_le_nhds, hl2] with s a b using a b
  · refine hwall.imp id fun hw => ?_
    filter_upwards [L e₂, hw] with s a b using a b

/-- Not at `P₂`, where the shock is normal. -/
theorem IsMaxPt.not_foot (hm : IsMaxPt γ u ε R m₀ F (footPt F)) (h : Local γ u δ cl Cm F)
    (hRδ : R < δ) (hγ : 1 < γ) (hu : 1 < u) (hη : 1 + η ≤ u ^ 2) {ε' : ℝ}
    (hε : 0 < ε) (hεε : ε ≤ ε') (hη0 : 0 < η)
    (hno : ∀ n t n1 c2 r β e e' A B C : ℝ,
      ¬ ShockMax (γ - 1) η Cm ε' n t n1 c2 r β e e' A B C) : False := by
  obtain ⟨hφ, p, hp, him, hflux⟩ := h.normal
  obtain ⟨l1, l2, l3, -⟩ := h.limit_props hm.mem (hm.lt.trans hRδ) hp
  have hmach := hm.eq p hp
  have hpn : ‖p‖ ^ 2 = p.re ^ 2 := by rw [Complex.sq_norm, normSq_apply, him]; ring
  set c := pseudoSoundSq γ u ‖p‖ (F.φ (footPt F)) with hc
  have ha : 0 < γ - 1 := by linarith
  have hf := h.foot_pos
  have hB : c = 1 + (γ - 1) / 2 * ((u + F.foot) ^ 2 - p.re ^ 2) := by
    have hn : ‖footPt F‖ ^ 2 = F.foot ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp [footPt]; ring
    rw [hc, pseudoSoundSq, soundSq, hpn, hφ, phi1, hn]
    simp only [footPt, ofReal_re]; ring
  have hup : 1 + η ≤ (u + F.foot) ^ 2 := by nlinarith
  have hc1 : 1 < c := one_lt_of_supersonic (t := 0) ha hB (by linarith) (by rw [← hpn]; linarith)
  have hr1 : 1 < c ^ (1 / (γ - 1)) := Real.one_lt_rpow hc1 (by positivity)
  have hflux' : c ^ (1 / (γ - 1)) * p.re = u + F.foot := hflux
  have hn0 : 0 < p.re := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ c ^ (1 / (γ - 1))) (not_lt.1 hcon)
    linarith
  refine hno p.re 0 (u + F.foot) c _ (bet m₀ ε R (footPt F)) 0 0 0 0 0
    { β_near := by rw [abs_le]; constructor <;> linarith [hm.bet_le, hm.le_bet]
      e_small := by rw [abs_zero]; linarith
      e'_small := by rw [abs_zero]; linarith
      mach := by rw [← hmach, hpn]; ring
      bernoulli := hB
      dens := rfl
      flux := hflux'
      order := by rw [← hflux']; nlinarith
      up := by linarith
      c2_le := l2
      β_le := hm.bet_le
      c2_pos := by linarith
      jump := by ring
      eqn := by ring
      tang := by ring
      inward := by linarith }

/-- Not on the open shock. -/
theorem IsMaxPt.not_shock (hm : IsMaxPt γ u ε R m₀ F x₀) (h : Local γ u δ cl Cm F)
    (hRδ : R < δ) (hγ : 1 < γ) (hR : 0 < R) (hε : 0 < ε) (hcl : 0 < cl)
    (hCm : 1 ≤ Cm) (hη : 0 < η) (hup : 1 + η ≤ ‖up u x₀‖ ^ 2) (him : 0 < x₀.im) (hsh : x₀ ∈ shockSet F)
    (hno : ∀ n t n1 c2 r β e e' A B C : ℝ, ¬ ShockMax (γ - 1) η Cm
      (ε * (1 + 2 / R + 2 / R ^ 2) * Cm) n t n1 c2 r β e e' A B C) : False := by
  have hx := hm.lt.trans hRδ
  obtain ⟨hfd, g, hg, he⟩ := h.smooth_shock x₀ hsh him hx
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm.ext h hRδ hg he
  have hsh' := hsh
  rw [shockSet, mem_ofPred_eq, coordT_eq him.le, coordS_eq him.le] at hsh'
  obtain ⟨hT, hS⟩ := hsh'
  rw [coordT_eq him.le] at hfd
  set θ := F.θ
  set T₀ := dot x₀ (tauV θ) with hT₀
  have hTδ : T₀ < δ := (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt hx)
  have hcs := Real.sin_sq_add_cos_sq θ
  set m := deriv F.f T₀ with hmdef
  -- the frame
  set k := (Real.sqrt (1 + m ^ 2))⁻¹ with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk2 : k ^ 2 * (1 + m ^ 2) = 1 := by
    rw [hk, inv_pow, Real.sq_sqrt (by positivity)]; exact inv_mul_cancel₀ (by positivity)
  set e₁ : ℂ := ⟨k * (m * Real.cos θ + Real.sin θ), k * (m * Real.sin θ - Real.cos θ)⟩ with he₁
  set e₂ : ℂ := ⟨-(k * (m * Real.sin θ - Real.cos θ)), k * (m * Real.cos θ + Real.sin θ)⟩ with he₂
  have hf : Frame e₁ e₂ := ⟨by
    simp only [he₁]
    linear_combination k ^ 2 * (1 + m ^ 2) * hcs + hk2, rfl, rfl⟩
  have ip1 : ∀ q : ℂ, ip q e₁ = -k * (dot q (nuV θ) - m * dot q (tauV θ)) := fun q => by
    simp only [ip, he₁, dot, nuV, tauV]; ring
  -- the shock as a curve
  let c : ℝ → ℂ := fun T => T * tauV θ + F.f T * nuV θ
  have hc0 : c T₀ = x₀ := by
    show (T₀ : ℂ) * tauV θ + F.f T₀ * nuV θ = x₀
    rw [← hS]; exact (frame_decomp θ x₀).symm
  have hcd : HasDerivAt c (k⁻¹ • e₂) T₀ := by
    have := ((hasDerivAt_id T₀).ofReal_comp.mul_const (tauV θ)).add
      (hfd.hasDerivAt.ofReal_comp.mul_const (nuV θ))
    refine this.congr_deriv ?_
    have hk' := hk0.ne'
    apply Complex.ext
    · simp only [he₂, tauV, nuV, add_re, re_ofReal_mul, smul_re, smul_eq_mul]
      field_simp; ring
    · simp only [he₂, tauV, nuV, add_im, im_ofReal_mul, smul_im, smul_eq_mul]
      field_simp; ring
  have hcc : Tendsto c (𝓝 T₀) (𝓝 x₀) := by
    have := hcd.continuousAt.tendsto; rwa [hc0] at this
  have hev : ∀ᶠ T in 𝓝 T₀, c T ∈ closure (upperR F) ∧ c T ∈ shockSet F ∧ 0 < (c T).im ∧
      ‖c T‖ < δ ∧ dot (c T) (tauV θ) = T := by
    filter_upwards [hcc.eventually (continuous_im.continuousAt.eventually (lt_mem_nhds him)),
      hcc.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)),
      lt_mem_nhds hT, gt_mem_nhds hTδ] with T t1 t2 t3 t4
    obtain ⟨f1, f2⟩ := dot_frame θ T (F.f T)
    have t5 := (max_lt_iff.1 (h.graph T t3 t4)).1
    refine ⟨mem_closure_of_line (v := -nuV θ) (h.enter t2 (Or.inl t1) (Or.inl ?_) ?_
      (Or.inr ⟨?_, ?_, ?_⟩)), ?_, t1, t2, f1⟩
    · show 0 < dot (c T) (nuV θ); rw [f2]; exact t5
    · show -(F.foot * Real.cos θ) < dot (c T) (tauV θ); rw [f1]; exact t3
    · show dot (c T) (nuV θ) = F.f (dot (c T) (tauV θ)); rw [f1, f2]
    · simp only [dot, nuV, tauV, neg_re, neg_im]; ring
    · simp only [dot, nuV, neg_re, neg_im]; nlinarith
    · rw [shockSet, mem_ofPred_eq, coordT_eq t1.le, coordS_eq t1.le]
      show -(F.foot * Real.cos θ) < dot (c T) (tauV θ) ∧ dot (c T) (nuV θ) = F.f (dot (c T) (tauV θ))
      rw [f1, f2]; exact ⟨t3, rfl⟩
  have hin : ∀ᶠ s : ℝ in 𝓝[>] 0, x₀ + s * -nuV θ ∈ upperR F :=
    h.enter hx (Or.inl him) (Or.inl (by
      show 0 < dot x₀ (nuV θ); rw [hS]; exact (max_lt_iff.1 (h.graph _ hT hTδ)).1)) hT
      (Or.inr ⟨hS, by simp only [dot, nuV, tauV, neg_re, neg_im]; ring, by
        simp only [dot, nuV, neg_re, neg_im]; nlinarith⟩)
  -- mass flux at shock points
  have hflx : ∀ᶠ T in 𝓝 T₀, cs γ u g (c T) ^ (1 / (γ - 1)) *
      (dot (grad g (c T)) (nuV θ) - deriv F.f T * dot (grad g (c T)) (tauV θ)) =
      dot (up u (c T)) (nuV θ) - deriv F.f T * dot (up u (c T)) (tauV θ) := by
    filter_upwards [hev, hcc.eventually m1] with T ⟨t1, t2, t3, t4, t5⟩ t6
    obtain ⟨-, -, s3, s4⟩ := t6 t1
    have := h.flux _ t2 t3 t4 _ s4
    rw [coordT_eq t3.le] at this
    change pseudoDens γ u _ _ * (_ - deriv F.f (dot (c T) (tauV θ)) * _) =
      _ - deriv F.f (dot (c T) (tauV θ)) * _ at this
    rw [t5, ← s3] at this
    exact this
  have htr : ∀ᶠ T in 𝓝 T₀, g (c T) = phi1 u (c T) := by
    filter_upwards [hev, hcc.eventually m1] with T ⟨t1, t2, t3, t4, t5⟩ t6
    rw [(t6 t1).2.2.1]; exact h.trace _ t2 t3 t4
  -- the mass flux condition as a scalar equation on the shock
  have hJ : ∀ᶠ T in 𝓝 T₀, jumpF γ u g (c T) = 0 := by
    filter_upwards [hev, hflx, htr.eventually_nhds,
      hcc.eventually (hg.eventually (by simp))] with T ⟨t1, t2, t3, t4, t5⟩ a1 a2 a3
    have fd := (h.smooth_shock _ t2 t3 t4).1
    rw [coordT_eq t3.le] at fd
    change DifferentiableAt ℝ F.f (dot (c T) (tauV θ)) at fd
    rw [t5] at fd
    have cd : HasDerivAt c (tauV θ + ((deriv F.f T : ℝ) : ℂ) * nuV θ) T :=
      (((hasDerivAt_id T).ofReal_comp.mul_const (tauV θ)).add
        (fd.hasDerivAt.ofReal_comp.mul_const (nuV θ))).congr_deriv (by simp)
    obtain ⟨L1, hL1, hL1v⟩ := hasFDerivAt_phi1 u (c T)
    have d1 := ((a3.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt T cd).unique
      ((hL1.comp_hasDerivAt T cd).congr_of_eventuallyEq a2)
    have d2 : ip (grad g (c T)) (tauV θ + ((deriv F.f T : ℝ) : ℂ) * nuV θ) =
        ip (up u (c T)) (tauV θ + ((deriv F.f T : ℝ) : ℂ) * nuV θ) := by
      rw [← D1_eq_ip, D1, d1, hL1v]
    simp only [ip, dot, tauV, nuV, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at d2 a1
    rw [jumpF]
    set r := cs γ u g (c T) ^ (1 / (γ - 1))
    set M := deriv F.f T
    set q := grad g (c T)
    set V := up u (c T)
    have hne : (1 + M ^ 2) ≠ 0 := by positivity
    have key : (1 + M ^ 2) * ((r * q.re - V.re) * (V.re - q.re) + (r * q.im - V.im) * (V.im - q.im))
        = 0 := by
      have b1 : (r * q.re - V.re) * (-Real.sin θ - M * Real.cos θ) +
          (r * q.im - V.im) * (Real.cos θ - M * Real.sin θ) = 0 := by linear_combination a1
      have b2 : (V.re - q.re) * (Real.cos θ - M * Real.sin θ) +
          (V.im - q.im) * (Real.sin θ + M * Real.cos θ) = 0 := by linear_combination -d2
      generalize r * q.re - V.re = A at *
      generalize r * q.im - V.im = B at *
      generalize V.re - q.re = C at *
      generalize V.im - q.im = D at *
      linear_combination (C * (-Real.sin θ - M * Real.cos θ) + D * (Real.cos θ - M * Real.sin θ)) *
        b1 + (A * (Real.cos θ - M * Real.sin θ) + B * (Real.sin θ + M * Real.cos θ)) * b2 -
        (1 + M ^ 2) * (A * C + B * D) * hcs
    exact (mul_eq_zero.1 key).resolve_left hne
  have hfl0 : cs γ u g x₀ ^ (1 / (γ - 1)) * D1 g e₁ x₀ = ip (up u x₀) e₁ := by
    have := hflx.self_of_nhds
    rw [hc0] at this
    rw [D1_eq_ip, ip1, ip1]; linear_combination -k * this
  have heq : WedgeShock.eqn γ u g x₀ = 0 := by
    have hf1 : Frame 1 I := ⟨by simp, by simp, by simp⟩
    have hct : ContinuousAt (eqF γ u 1 I g) x₀ := by
      have a0 : ContinuousAt g x₀ := hg.continuousAt
      have a1 : ∀ w, ContinuousAt (D1 g w) x₀ := fun w =>
        (contDiffAt_fderiv_apply hg w).continuousAt
      have a2 : ∀ v w, ContinuousAt (D2 g v w) x₀ := fun v w =>
        ((((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
          (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt
      have b1 := a1 1
      have b2 := a1 I
      have c1 := a2 1 1
      have c2 := a2 1 I
      have c3 := a2 I I
      unfold eqF
      fun_prop
    have : (𝓝[upperR F] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hm.mem
    rw [← hf1.eqF_eq hg]
    refine tendsto_nhds_unique (l := 𝓝[upperR F] x₀) (hct.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(h.ext_data hx hg he).2, (hg.eventually (by simp)).filter_mono
      nhdsWithin_le_nhds] with y y1 y2
    rw [hf1.eqF_eq y2, y1]
  refine hno _ _ _ _ _ _ _ _ _ _ _ (shock_point (c := c) (w := -nuV θ) (α := k) (μ := -k * m)
    hγ hf hg heq hR hε hm.lt.le hCm hc0 hcd (inv_ne_zero hk0.ne') htr hJ hfl0 m2 ?_ ?_ hk0 ?_ hup hη
    (hcl.trans_le m3) m4 hm.bet_le hm.le_bet)
  · filter_upwards [hev, hcc.eventually m1] with T t1 t2 using (t2 t1.1).1
  · apply Complex.ext
    · simp only [he₁, he₂, nuV, neg_re, add_re, smul_re, smul_eq_mul]
      linear_combination -Real.sin θ * hk2
    · simp only [he₁, he₂, nuV, neg_im, add_im, smul_im, smul_eq_mul]
      linear_combination Real.cos θ * hk2
  · filter_upwards [hin, (eventually_line m1 (-nuV θ)).filter_mono nhdsWithin_le_nhds] with s a b
    exact ⟨(b (subset_closure a)).1, (b (subset_closure a)).2.1⟩

/-- **One flow.** With `ε₀` depending only on `γ, u, R` and the bounds `cl ≤ c² ≤ Cm`:
`M² + ε (1 - |x|²/R²) ≤ 1` in the upper region near the vertex. -/
theorem one_flow (hγ : 1 < γ) (hu : 1 < u) (hcl : 0 < cl) (hCm : 1 ≤ Cm) (hR : 0 < R) (hη : 0 < η)
    (hup : ∀ x : ℂ, ‖x‖ ≤ R → 1 + η ≤ ‖up u x‖ ^ 2) :
    ∃ ε > 0, ε < 1 ∧ ∀ F δ, R < δ → Local γ u δ cl Cm F → ∀ x ∈ upperR F, ‖x‖ ≤ R →
      ‖grad F.φ x‖ ^ 2 ≤ (1 - ε * (1 - ‖x‖ ^ 2 / R ^ 2)) * cs γ u F.φ x := by
  have ha : 0 < γ - 1 := by linarith
  obtain ⟨ε₁, hε₁, H₁⟩ := no_smooth_max (Cm := Cm) ha hcl
  obtain ⟨ε₂, hε₂, H₂⟩ := no_shock_max (Cm := Cm) ha hη
  set B := 1 + 2 / R + 2 / R ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have k1 : 0 < 2 / R := by positivity
    have k2 : 0 < 2 / R ^ 2 := by positivity
    linarith
  have hB0 : 0 < B := by linarith
  have hCm0 : 0 < Cm := by linarith
  set ε := min (1 / 2) (min (ε₁ / B) (ε₂ / (B * Cm))) with hεd
  have hε0 : 0 < ε := by positivity
  have i1 : ε * B ≤ ε₁ :=
    (le_div_iff₀ hB0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have i2 : ε * B * Cm ≤ ε₂ := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have i3 : ε ≤ 1 / 2 := min_le_left _ _
  refine ⟨ε, hε0, by linarith, fun F δ hRδ h x hxU hxR => ?_⟩
  -- limits of the gradient exist on the closed region
  have hlim : ∀ y ∈ closure (upperR F), ‖y‖ < δ →
      ∃ p, Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 p) := by
    intro y hy hyδ
    have viaC3 : y ≠ 0 → y ≠ footPt F → y ∉ shockSet F →
        ∃ p, Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 p) := fun a b c => by
      obtain ⟨g, hg, he⟩ := h.smooth y hy hyδ a b c
      exact ⟨_, ((h.ext_data hyδ (hg.of_le (by norm_num)) he).1.self_of_nhds hy).2⟩
    by_cases y0 : y = 0
    · exact ⟨0, y0 ▸ h.vertex⟩
    by_cases y1 : y = footPt F
    · obtain ⟨-, p, hp, -⟩ := h.normal
      exact ⟨p, y1 ▸ hp⟩
    by_cases y2 : y ∈ shockSet F
    · have him : 0 < y.im := by
        rcases h.cases hy hyδ with c | c | ⟨t, rfl, t1, t2⟩ | c | c | c
        · exact absurd c y0
        · exact absurd c y1
        · exact absurd y2 (h.axis_facts t1 t2 hyδ).1
        · exact c.1
        · exact (mem_upperR.1 c).1
        · exact c.1
      obtain ⟨-, g, hg, he⟩ := h.smooth_shock y y2 him hyδ
      exact ⟨_, ((h.ext_data hyδ hg he).1.self_of_nhds hy).2⟩
    · exact viaC3 y0 y1 y2
  -- the maximum
  set K := closure (upperR F) ∩ Metric.closedBall 0 R with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_left isClosed_closure
  have hKδ : ∀ y ∈ K, ‖y‖ < δ := fun y hy => (mem_closedBall_zero_iff.1 hy.2).trans_lt hRδ
  let P : ℂ → ℂ := extendFrom (upperR F) (grad F.φ)
  have hPt : ∀ y ∈ K, Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 (P y)) := fun y hy =>
    tendsto_extendFrom (hlim y hy.1 (hKδ y hy))
  have hPc : ContinuousOn P K := continuousOn_extendFrom inter_subset_left
    fun y hy => hlim y hy.1 (hKδ y hy)
  have hφc : ContinuousOn F.φ K := fun y hy =>
    (h.contφ y hy.1 (hKδ y hy)).mono inter_subset_left
  let C : ℂ → ℝ := fun y => pseudoSoundSq γ u ‖P y‖ (F.φ y)
  have hCc : ContinuousOn C K := by
    show ContinuousOn (fun y => pseudoSoundSq γ u ‖P y‖ (F.φ y)) K
    unfold pseudoSoundSq soundSq
    fun_prop
  have hprops := fun y (hy : y ∈ K) => h.limit_props hy.1 (hKδ y hy) (hPt y hy)
  have hC0 : ∀ y ∈ K, 0 < C y := fun y hy => hcl.trans_le (hprops y hy).1
  let w : ℂ → ℝ := fun y => ‖P y‖ ^ 2 / C y + ε * (1 - ‖y‖ ^ 2 / R ^ 2)
  have hwc : ContinuousOn w K :=
    ((hPc.norm.pow 2).div hCc fun y hy => (hC0 y hy).ne').add (by fun_prop)
  have hxK : x ∈ K := ⟨subset_closure hxU, mem_closedBall_zero_iff.2 hxR⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ hwc
  have hPx : P x = grad F.φ x := by
    have hmem : upperR F ∈ 𝓝 x :=
      (h.nhds_open (hKδ x hxK)).self_of_nhds hxU
    have hreg : ContinuousAt (grad F.φ) x := by
      have hn : 𝓝[upperR F] x = 𝓝 x := nhdsWithin_eq_nhds.2 hmem
      have h1 := hPt x hxK
      rw [hn] at h1
      exact continuousAt_of_tendsto_nhds h1
    exact extendFrom_eq (subset_closure hxU) (hreg.tendsto.mono_left nhdsWithin_le_nhds)
  by_contra hcon
  have hw1 : 1 < w x := by
    have hCx : C x = cs γ u F.φ x := by show pseudoSoundSq γ u ‖P x‖ (F.φ x) = _; rw [hPx]; rfl
    show 1 < ‖P x‖ ^ 2 / C x + _
    rw [hPx, hCx]
    have := (lt_div_iff₀ (hCx ▸ hC0 x hxK)).2 (not_le.1 hcon)
    linarith
  have hw0 : 1 < w x₀ := hw1.trans_le (hmax hxK)
  have hx0δ := hKδ x₀ hx₀
  have hb0 : bet (w x₀) ε R x₀ = ‖P x₀‖ ^ 2 / C x₀ := by
    rw [bet_eq]; show ‖P x₀‖ ^ 2 / C x₀ + _ - _ = _; ring
  have hble : bet (w x₀) ε R x₀ ≤ 1 := by
    rw [hb0]; exact (div_le_one (hC0 x₀ hx₀)).2 (hprops x₀ hx₀).2.2.1
  have hPuniq : ∀ y ∈ K, ∀ p, Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 p) → p = P y := by
    intro y hy p hp
    have : (𝓝[upperR F] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.1
    exact tendsto_nhds_unique hp (hPt y hy)
  have hm : IsMaxPt γ u ε R (w x₀) F x₀ :=
    { mem := hx₀.1
      lt := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx₀.2) fun hh => ?_
        rw [bet_eq, hh, div_self (by positivity)] at hble
        linarith
      le := fun y hy hyR p hp => by
        have hyK : y ∈ K := ⟨hy, mem_closedBall_zero_iff.2 hyR⟩
        rw [hPuniq y hyK p hp]
        have : w y ≤ w x₀ := hmax hyK
        rw [← div_le_iff₀ (hC0 y hyK), bet_eq]
        have e : w y = ‖P y‖ ^ 2 / C y + ε * (1 - ‖y‖ ^ 2 / R ^ 2) := rfl
        linarith
      eq := fun p hp => by
        rw [hPuniq x₀ hx₀ p hp, hb0]
        exact (div_mul_cancel₀ _ (hC0 x₀ hx₀).ne').symm
      bet_le := hble
      le_bet := by
        rw [bet_eq]
        have : 0 ≤ ε * (‖x₀‖ ^ 2 / R ^ 2) := by positivity
        linarith }
  clear_value w
  generalize w x₀ = m₀ at hm
  have n1 : ∀ s c2 β b1 b2 bb g11 g12 g22 T111 T122 : ℝ, ¬ SmoothMax (γ - 1) cl Cm
      (ε * (1 + 2 / R + 2 / R ^ 2)) s c2 β b1 b2 bb g11 g12 g22 T111 T122 := H₁ _ i1
  have n2 : ∀ n t n1 c2 r β e e' A B' C : ℝ, ¬ ShockMax (γ - 1) η Cm
      (ε * (1 + 2 / R + 2 / R ^ 2) * Cm) n t n1 c2 r β e e' A B' C := H₂ _ i2
  rcases h.cases hx₀.1 hx0δ with c | c | ⟨t, c, t1, t2⟩ | ⟨c1, c2⟩ | c | ⟨c1, c2⟩
  · -- the vertex
    subst c
    have := hm.eq 0 h.vertex
    rw [norm_zero] at this
    have hc := (h.limit_props hx₀.1 hx0δ h.vertex).1
    rw [norm_zero] at hc
    have h1 : 0 < bet m₀ ε R 0 := by linarith [hm.le_bet]
    have := mul_pos h1 (hcl.trans_le hc)
    linarith
  · -- `P₂`
    subst c
    refine hm.not_foot h hRδ hγ hu ?_ hε0 ?_ hη n2
    · have := hup 0 (by simpa using hR.le)
      simpa [up] using this
    · rw [mul_assoc]
      exact le_mul_of_one_le_right hε0.le (one_le_mul_of_one_le_of_one_le hB1 hCm)
  · -- the axis
    subst c
    obtain ⟨f1, f2⟩ := h.axis_facts t1 t2 hx0δ
    have hne : (t : ℂ) ≠ 0 := by simpa using t2.ne
    have hne2 : (t : ℂ) ≠ footPt F := by
      rw [footPt]; exact fun hh => t1.ne' (ofReal_injective hh)
    obtain ⟨g, hg, he⟩ := h.smooth _ f2 hx0δ hne hne2 f1
    have hg2 : ContDiffAt ℝ 2 g (t : ℂ) := hg.of_le (by norm_num)
    have hd := (h.ext_data hx0δ hg2 he).1
    have near : ∀ᶠ s : ℝ in 𝓝 0, (t : ℂ) + s * 1 ∈ closure (upperR F) ∧
        D1 g I ((t : ℂ) + s * 1) = 0 := by
      have b1 : ∀ᶠ s : ℝ in 𝓝 0, -F.foot < t + s ∧ t + s < 0 := by
        have : ContinuousAt (fun s : ℝ => t + s) 0 := by fun_prop
        exact (this.eventually (lt_mem_nhds (by simpa using t1))).and
          (this.eventually (gt_mem_nhds (by simpa using t2)))
      filter_upwards [b1, eventually_line hd 1, eventually_line
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hx0δ)) 1] with s s1 s2 s3
      have e : (t : ℂ) + s * 1 = ((t + s : ℝ) : ℂ) := by push_cast; ring
      rw [e] at s2 s3 ⊢
      have m := (h.axis_facts s1.1 s1.2 s3).2
      exact ⟨m, h.slip_axis _ s1.1 s1.2 s3 _ (s2 m).2⟩
    refine hm.not_smooth h hRδ hR hε0 hg he (e₁ := 1) (e₂ := I) ⟨by simp, by simp, by simp⟩ ?_
      (near.mono fun s hs => hs.1) ?_ (Or.inl ⟨?_, by simp [ip]⟩) n1
    · have := near.self_of_nhds.2; rwa [line_zero] at this
    · have hx' := f2
      have hs : 0 < Real.sin F.θ :=
        Real.sin_pos_of_pos_of_lt_pi h.angle_pos (by linarith [Real.pi_pos, h.angle_lt])
      have hmm := axisSeg_subset_region h.graph h.angle_pos h.angle_lt
        ((norm_nonneg _).trans_lt hx0δ) ⟨t, ⟨t1, t2⟩, rfl⟩
      rw [region, mem_ofPred_eq, coordT_eq (by simp), coordS_eq (by simp)] at hmm
      exact (h.enter hx0δ (Or.inr (by simp)) (Or.inl hmm.1) hmm.2.1 (Or.inl hmm.2.2)).mono
        fun s hs => subset_closure hs
    · rw [D2_symm hg2]
      have h2' : ContDiffAt ℝ 2 g ((t : ℂ) + ((0 : ℝ) : ℂ) * 1) := by rwa [line_zero]
      have := (line_D1 h2' I).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (near.mono fun s hs => hs.2))
      rwa [line_zero] at this
  · -- the wedge
    obtain ⟨f1, f2⟩ := h.wedge_facts c1 c2 hx0δ
    have hne : x₀ ≠ 0 := by rintro rfl; simp at c1
    have hne2 : x₀ ≠ footPt F := by rintro rfl; simp [footPt] at c1
    obtain ⟨g, hg, he⟩ := h.smooth _ hx₀.1 hx0δ hne hne2 f1
    have hg2 : ContDiffAt ℝ 2 g x₀ := hg.of_le (by norm_num)
    have hd := (h.ext_data hx0δ hg2 he).1
    have hττ := Real.sin_sq_add_cos_sq F.θ
    have near : ∀ᶠ s : ℝ in 𝓝 0, x₀ + s * tauV F.θ ∈ closure (upperR F) ∧
        D1 g (nuV F.θ) (x₀ + s * tauV F.θ) = 0 := by
      filter_upwards [eventually_line hd (tauV F.θ), eventually_line
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hx0δ)) (tauV F.θ), eventually_line
        (continuous_im.continuousAt.eventually (lt_mem_nhds c1)) (tauV F.θ)] with s s2 s3 s4
      have k : dot (x₀ + s * tauV F.θ) (nuV F.θ) = 0 := by
        rw [dot_add_mul, c2]; simp only [dot, tauV, nuV]; ring
      have m := mem_closure_of_line (h.wedge_facts s4 k s3).2
      refine ⟨m, ?_⟩
      rw [D1_eq_ip]
      exact h.slip_wedge _ s4 (by rw [coordS_eq s4.le]; exact k) s3 _ (s2 m).2
    refine hm.not_smooth h hRδ hR hε0 hg he (e₁ := tauV F.θ) (e₂ := nuV F.θ)
      ⟨by simp only [tauV]; linarith, rfl, rfl⟩ ?_
      (near.mono fun s hs => hs.1) (f2.mono fun s hs => subset_closure hs)
      (Or.inl ⟨?_, c2⟩) n1
    · have := near.self_of_nhds.2; rwa [line_zero] at this
    · rw [D2_symm hg2]
      have h2' : ContDiffAt ℝ 2 g (x₀ + ((0 : ℝ) : ℂ) * tauV F.θ) := by rwa [line_zero]
      have := (line_D1 h2' (nuV F.θ)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (near.mono fun s hs => hs.2))
      rwa [line_zero] at this
  · -- inside
    have c' := mem_upperR.1 c
    have hne : x₀ ≠ 0 := by rintro rfl; simp at c'
    have hne2 : x₀ ≠ footPt F := by rintro rfl; simp [footPt] at c'
    have hns : x₀ ∉ shockSet F := fun hh => absurd hh.2 (ne_of_lt c.1.2.2)
    obtain ⟨g, hg, he⟩ := h.smooth _ hx₀.1 hx0δ hne hne2 hns
    obtain ⟨e₁, e₂, hf, hp⟩ := exists_frame g x₀
    have hl : ∀ v : ℂ, ∀ᶠ s : ℝ in 𝓝 0, x₀ + s * v ∈ closure (upperR F) := fun v =>
      (eventually_line ((h.nhds_open hx0δ).self_of_nhds c) v).mono fun s hs => subset_closure hs
    exact hm.not_smooth h hRδ hR hε0 hg he hf hp (hl e₁)
      ((hl e₂).filter_mono nhdsWithin_le_nhds) (Or.inr (hl e₂)) n1
  · exact hm.not_shock h hRδ hγ hR hε0 hcl hCm hη (hup x₀ hm.lt.le) c1 c2 n2

end MachBound
