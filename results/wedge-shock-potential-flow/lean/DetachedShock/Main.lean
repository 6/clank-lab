import DetachedShock.WeakMax

/-! # No detached regular reflection when a steady shock along the wedge exists -/

open Set Filter Topology Complex

namespace DetachedShock
namespace FlowCore

variable {D : Data} {θ : ℝ} (F : FlowCore D θ)

theorem hasDeriv_φ₁ (x : ℂ) : HasFDerivAt D.φ₁ (dotL ((D.u₁ : ℂ) - x)) x := by
  have h1 := (((reCLM.hasFDerivAt (x := x)).sub_const D.ξ₀).const_mul D.u₁)
  refine (((hasDeriv_sq x).neg.add h1).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [Data.φ₁]
  · refine ContinuousLinearMap.ext fun e => ?_
    simp [dot]; ring

/-- Minimality of `u` at a point of the closure, in a direction pointing into `Ω`. -/
theorem min_direction {q x e : ℂ} (hx : x ∈ closure F.Ω)
    (hmin : ∀ y ∈ closure F.Ω, F.cmp q x ≤ F.cmp q y)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ F.Ω) : 0 ≤ dot (F.V x + x - q) e :=
  dir_nonneg (W := fun y => F.V y + y - q) (F.continuousOn_cmp q)
    (fun _ hy => F.hasDeriv_cmp q hy) (by have := F.V_cont; fun_prop) hx he hmin

/-- Where `ϕ = ϕ₁`, `u = ((u₁,0) - q) · ξ`. -/
theorem cmp_of_eq (q : ℂ) {x : ℂ} (h : F.φ x = D.φ₁ x) :
    F.cmp q x = dot ((D.u₁ : ℂ) - q) x := by
  simp only [cmp, h, Data.φ₁, dot, map_zero, zero_re, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

/-- Minimality of `u` along the shock, where `u = ((u₁,0) - q) · ξ`. -/
theorem min_along_shock {q x e : ℂ} (hφ : F.φ x = D.φ₁ x)
    (hmin : ∀ y ∈ closure F.Ω, F.cmp q x ≤ F.cmp q y)
    (he : e ∈ posTangentConeAt F.Γshock x) : 0 ≤ dot ((D.u₁ : ℂ) - q) e :=
  dot_nonneg_of_direction he fun y hy => by
    rw [← F.cmp_of_eq q hφ, ← F.cmp_of_eq q (F.shock_eq y hy)]
    exact hmin y (F.shock_closure hy)

/-! ### Points of the open shock -/

theorem dot_smul_right (a b : ℂ) (t : ℝ) : dot a (t • b) = t * dot a b := by
  simp [dot]; ring

theorem dot_add_right (a b c : ℂ) : dot a (b + c) = dot a b + dot a c := by
  simp [dot]; ring

theorem dot_tangent_self (n : ℂ) : dot (-I * n) n = 0 := by simp [dot]; ring

theorem dot_self_tangent (n : ℂ) : dot n (-I * n) = 0 := by simp [dot]; ring

theorem dot_self (n : ℂ) : dot n n = normSq n := by rw [normSq_apply]; rfl

theorem dot_tangent_tangent (n : ℂ) : dot (-I * n) (-I * n) = normSq n := by
  rw [normSq_apply]; simp [dot]; ring

/-- All multiples of the tangent (the proof uses `s = 1` and `s = -1`) are limiting directions of the shock. -/
theorem shock_tangent {x : ℂ} (hx : x ∈ F.Γshock) (s : ℝ) :
    s • (-I * F.ν x) ∈ posTangentConeAt F.Γshock x := by
  obtain ⟨r, f, hr, hf0, hf, hball⟩ := F.shock_graph x hx
  have hn := F.ν_unit x hx
  set n := F.ν x
  set τ : ℂ := -I * n
  have hd1 : HasDerivAt (fun t : ℝ => s * t) s 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
  have hg : HasDerivAt (fun t : ℝ => f (s * t)) 0 0 := by
    have h0 : HasDerivAt f 0 (s * 0) := by simpa using hf
    have h1 := h0.comp (0 : ℝ) hd1
    rw [zero_mul] at h1
    exact h1
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * f (s * t)) (𝓝[>] 0) (𝓝 0) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hg).mono_left (nhdsGT_le_nhdsNE 0)
    simpa [hf0] using this
  have hdc : Tendsto (fun t : ℝ => (s * t) • τ + f (s * t) • n) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ => (s * t) • τ + f (s * t) • n) 0 :=
      (hd1.continuousAt.smul continuousAt_const).add (hg.continuousAt.smul continuousAt_const)
    simpa [hf0] using h1.tendsto
  have hd0 := hdc.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => (Real.toNNReal t)⁻¹)
    (fun t => (s * t) • τ + f (s * t) • n) hd0 ?_ ?_
  · have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + ((s * t) • τ + f (s * t) • n) ∈ Metric.ball x r := by
      have := hd0.const_add x
      rw [add_zero] at this
      exact this.eventually (Metric.ball_mem_nhds x hr)
    filter_upwards [hb] with t ht
    refine ((hball _ ht).2).2 ?_
    rw [add_sub_cancel_left]
    rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right,
      dot_smul_right, dot_self_tangent, dot_self, dot_tangent_self, dot_tangent_tangent, hn]
    simp
  · have hlim : Tendsto (fun t : ℝ => s • τ + (t⁻¹ * f (s * t)) • n) (𝓝[>] 0) (𝓝 (s • τ)) := by
      have := (hslope.smul_const n).const_add (s • τ)
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [NNReal.smul_def, NNReal.coe_inv, Real.coe_toNNReal t ht0.le, smul_add, smul_smul,
      smul_smul]
    congr 2
    field_simp

/-- The interior normal points into `Ω`. -/
theorem shock_normal {x : ℂ} (hx : x ∈ F.Γshock) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • F.ν x ∈ F.Ω := by
  obtain ⟨r, f, hr, hf0, -, hball⟩ := F.shock_graph x hx
  have hn := F.ν_unit x hx
  filter_upwards [(line_tendsto x (F.ν x)).eventually (Metric.ball_mem_nhds x hr),
    self_mem_nhdsWithin] with t ht ht0
  refine ((hball _ ht).1).2 ?_
  rw [add_sub_cancel_left, dot_smul_right, dot_smul_right, dot_tangent_self, dot_self, hn, mul_zero,
    hf0, mul_one]
  exact ht0

/-- The tangential derivatives of `ϕ` and `ϕ₁` agree on the shock, (8.1.14). Only `ϕ = ϕ₁` on the shock and
the gradient from inside are used. -/
theorem shock_tangential {x : ℂ} (hx : x ∈ F.Γshock) :
    dot (F.V x) (-I * F.ν x) = dot ((D.u₁ : ℂ) - x) (-I * F.ν x) := by
  obtain ⟨r, f, hr, hf0, hf, hball⟩ := F.shock_graph x hx
  have hn := F.ν_unit x hx
  set n := F.ν x
  set τ : ℂ := -I * n with hτ
  have hT : ∀ a b : ℝ, dot τ (a • τ + b • n) = a := by
    intro a b
    rw [dot_add_right, dot_smul_right, dot_smul_right, hτ, dot_tangent_tangent, dot_tangent_self,
      hn]; ring
  have hS : ∀ a b : ℝ, dot n (a • τ + b • n) = b := by
    intro a b
    rw [dot_add_right, dot_smul_right, dot_smul_right, hτ, dot_self_tangent, dot_self, hn]; ring
  have hc1 : Tendsto (fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • n)) (𝓝 0) (𝓝 x) := by
    have : Continuous fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • n) := by fun_prop
    simpa using this.tendsto 0
  have hc2 : Tendsto (fun t : ℝ => x + (t • τ + f t • n)) (𝓝 0) (𝓝 x) := by
    have h1 : ContinuousAt (fun t : ℝ => x + (t • τ + f t • n)) 0 :=
      continuousAt_const.add ((continuousAt_id.smul continuousAt_const).add
        (hf.continuousAt.smul continuousAt_const))
    simpa [hf0] using h1.tendsto
  have hφ₁ : Continuous D.φ₁ := continuous_iff_continuousAt.2 fun y => (hasDeriv_φ₁ y).continuousAt
  have h := tangential_eq_zero (Ω := F.Ω) (w := fun y => F.φ y - D.φ₁ y)
    (W := fun y => F.V y - ((D.u₁ : ℂ) - y)) (x := x) (τ := τ) (n := n) (f := f)
    (F.φ_cont.sub hφ₁.continuousOn)
    (fun y hy => ((F.hasDeriv y hy).sub (hasDeriv_φ₁ y)).congr_fderiv
      (ContinuousLinearMap.ext fun e => by simp [dot]; ring))
    (by have := F.V_cont; fun_prop) (F.shock_closure hx) hf0 hf
    (by
      filter_upwards [hc1.eventually (Metric.ball_mem_nhds x hr)] with p hp hlt
      refine ((hball _ hp).1).2 ?_
      rw [add_sub_cancel_left, hT, hS]; exact hlt)
    (by
      filter_upwards [hc2.eventually (Metric.ball_mem_nhds x hr)] with t ht
      have hm : x + (t • τ + f t • n) ∈ F.Γshock := by
        refine ((hball _ ht).2).2 ?_
        rw [add_sub_cancel_left, hT, hS]
      exact ⟨F.shock_closure hm, by rw [F.shock_eq _ hm, sub_self]⟩)
  simp only [dot, sub_re, sub_im] at h ⊢
  linarith

/-- `|w|²` in the frame of a unit vector. -/
theorem normSq_frame (w : ℂ) {n : ℂ} (hn : normSq n = 1) :
    normSq w = dot w n ^ 2 + dot w (-I * n) ^ 2 := by
  rw [normSq_apply] at hn ⊢
  simp only [dot, mul_re, mul_im, neg_re, neg_im, I_re, I_im]
  linear_combination (-(w.re * w.re + w.im * w.im)) * hn

theorem shock_not_sonic {x : ℂ} (hx : x ∈ F.Γshock) : x ∉ F.Γsonic := fun h =>
  Set.disjoint_left.1 F.shock_sonic hx h

theorem P₂_not_sonic : F.P₂ ∉ F.Γsonic := fun h =>
  Set.disjoint_left.1 F.sonic_sym h (left_mem_segment _ _ _)

/-- **[B] Lemma 8.1.7, the part used:** the flow of state (1) enters `Ω` through the shock. -/
theorem inflow {x : ℂ} (hx : x ∈ F.Γshock) : 0 < dot ((D.u₁ : ℂ) - x) (F.ν x) := by
  have hset : insert F.P₂ F.Γshock = F.σ '' Ioc 0 1 := by
    rw [F.σ_image, ← F.σ_one, ← image_insert_eq, Ioo_insert_right zero_lt_one]
  have hpre : IsPreconnected (insert F.P₂ F.Γshock) := by
    rw [hset]
    exact isPreconnected_Ioc.image _ (F.σ_cont.mono Ioc_subset_Icc_self)
  have hcont : ContinuousOn (fun y => dot ((D.u₁ : ℂ) - y) (F.ν y)) (insert F.P₂ F.Γshock) := by
    have h1 := continuous_re.comp_continuousOn F.ν_cont
    have h2 := continuous_im.comp_continuousOn F.ν_cont
    simp only [Function.comp_def] at h1 h2
    unfold dot
    exact ((by fun_prop : ContinuousOn (fun y : ℂ => ((D.u₁ : ℂ) - y).re) _).mul h1).add
      ((by fun_prop : ContinuousOn (fun y : ℂ => ((D.u₁ : ℂ) - y).im) _).mul h2)
  have hP₂ : 0 < dot ((D.u₁ : ℂ) - F.P₂) (F.ν F.P₂) := by
    rw [F.ν_P₂]
    have := D.u₁_pos
    have := F.P₂_re
    simp [dot]; linarith
  by_contra hneg
  push Not at hneg
  obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value (mem_insert_of_mem _ hx) (mem_insert _ _) hcont
    ⟨hneg, hP₂.le⟩
  simp only at hz0
  rcases hz with rfl | hz
  · exact hP₂.ne' hz0
  have hell := F.elliptic z (F.shock_closure hz) (F.shock_not_sonic hz)
  have hc : 0 < D.cSq (normSq (F.V z)) (F.φ z) := (normSq_nonneg _).trans_lt hell
  have hρ : 0 < D.ρ (normSq (F.V z)) (F.φ z) := Real.rpow_pos_of_pos hc _
  have hm := F.shock_mass z hz
  rw [hz0, mul_zero] at hm
  have h0 := (mul_eq_zero.1 hm).resolve_left hρ.ne'
  have hn := F.ν_unit z hz
  have hsq : normSq (F.V z) = normSq ((D.u₁ : ℂ) - z) := by
    rw [normSq_frame _ hn, normSq_frame ((D.u₁ : ℂ) - z) hn, h0, hz0, F.shock_tangential hz]
  rw [F.shock_eq z hz, D.cSq_of_eq, hsq, sub_self, mul_zero, add_zero] at hell
  exact absurd (F.shock_outside z hz) (not_le.2 hell)

/-! ### The comparison state -/

/-- The comparison state: velocity `q = s (cos θ, sin θ)` behind a steady shock. -/
theorem q_facts {θ : ℝ} {s : ℝ} (hs : 0 < s)
    (h : D.IsShockState (s * wedgeDir θ)) :
    s * Real.cos θ < D.u₁ ∧ s < D.u₁ * Real.cos θ := by
  obtain ⟨d, a, -, ha, hd, hN, hS, -⟩ := Data.IsShockState.normal D h
  have h1 : D.u₁ - s * Real.cos θ = a * d.re := by
    simpa [wedgeDir] using congrArg Complex.re hd
  have h2 : -(s * Real.sin θ) = a * d.im := by
    simpa [wedgeDir] using congrArg Complex.im hd
  have hu := D.u₁_pos
  have hsc := Real.sin_sq_add_cos_sq θ
  simp [dot, wedgeDir] at hN hS
  constructor
  · have : 0 < D.u₁ * (D.u₁ - s * Real.cos θ) := by
      have : 0 < a * (D.u₁ * d.re) := mul_pos ha (by linarith)
      nlinarith
    have := (pos_iff_pos_of_mul_pos this).1 hu
    linarith
  · have e : s * (D.u₁ * Real.cos θ - s) = a * (s * Real.cos θ * d.re + s * Real.sin θ * d.im) := by
      linear_combination s * Real.cos θ * h1 + s * Real.sin θ * h2 + s ^ 2 * hsc
    have : 0 < s * (D.u₁ * Real.cos θ - s) := by rw [e]; exact mul_pos ha hN
    have := (pos_iff_pos_of_mul_pos this).1 hs
    linarith

/-- **Step 4.** No minimum with `u < 0` on the open shock. -/
theorem no_min_shock {q x : ℂ} (hq : D.IsShockState q) (hx : x ∈ F.Γshock)
    (hneg : F.cmp q x < 0) (hmin : ∀ y ∈ closure F.Ω, F.cmp q x ≤ F.cmp q y) : False := by
  obtain ⟨d, a, hd1, ha, hd, hN, hS, hmass⟩ := Data.IsShockState.normal D hq
  obtain ⟨-, -, -, -, -, hbase⟩ := hq
  have hxc := F.shock_closure hx
  have hn := F.ν_unit x hx
  have hin := F.inflow hx
  have htan := F.shock_tangential hx
  have hm := F.shock_mass x hx
  have hell := F.elliptic x hxc (F.shock_not_sonic hx)
  have t1 := F.min_along_shock (F.shock_eq x hx) hmin (F.shock_tangent hx 1)
  have t2 := F.min_along_shock (F.shock_eq x hx) hmin (F.shock_tangent hx (-1))
  have t3 := F.min_direction hxc hmin (F.shock_normal hx)
  rw [dot_smul_right] at t1 t2
  rw [F.cmp_of_eq q (F.shock_eq x hx), hd] at hneg
  rw [Data.ρ, F.shock_eq x hx, D.cSq_of_eq] at hm
  rw [F.shock_eq x hx, D.cSq_of_eq] at hell
  generalize F.ν x = n at *
  generalize F.V x = p at *
  have hdt : dot d (-I * n) = 0 := by
    have e : dot ((D.u₁ : ℂ) - q) (-I * n) = 0 := by linarith
    rw [hd] at e
    have : a * dot d (-I * n) = 0 := by
      rw [← e]; simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  have hda : dot (a * d) x = a * dot d x := by
    simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
  rw [hda] at hneg
  have hζ : 0 < -dot d x := by
    by_contra h
    have := mul_nonneg ha.le (by linarith : 0 ≤ dot d x)
    linarith
  -- `d = κ n`
  have hκ : d = (dot d n : ℝ) * n := by
    rw [normSq_apply] at hn
    simp only [dot, mul_re, mul_im, neg_re, neg_im, I_re, I_im] at hdt
    apply Complex.ext
    · simp only [dot, re_ofReal_mul]
      linear_combination (-d.re) * hn + n.im * hdt
    · simp only [dot, im_ofReal_mul]
      linear_combination (-d.im) * hn - n.re * hdt
  have hup : dot ((D.u₁ : ℂ) - x) d = dot (D.u₁ : ℂ) d - dot d x := by
    simp only [dot, sub_re, sub_im]; ring
  have hκ2 : dot d n ^ 2 = 1 := by
    have := normSq_frame d hn
    rw [hd1, hdt] at this
    linarith
  have hκ1 : dot d n = 1 := by
    have e : dot ((D.u₁ : ℂ) - x) d = dot d n * dot ((D.u₁ : ℂ) - x) n := by
      conv_lhs => rw [hκ]
      simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
    have h1 : 0 < dot d n * dot ((D.u₁ : ℂ) - x) n := by rw [← e, hup]; linarith
    have h2 := (pos_iff_pos_of_mul_pos h1).2 hin
    nlinarith
  have hdn : d = n := by rw [hκ1] at hκ; simpa using hκ
  subst hdn
  set N := dot q d
  set S := dot (D.u₁ : ℂ) d
  set ζ := -dot d x with hζdef
  have hup' : dot ((D.u₁ : ℂ) - x) d = S + ζ := by rw [hup]; ring
  have hk : 1 / (2 * ((D.γ - 1) / 2)) = 1 / (D.γ - 1) := by congr 1; ring
  have hdiff : D.u₁ ^ 2 - normSq q = S ^ 2 - N ^ 2 := by
    have h1 : D.u₁ - q.re = a * d.re := by simpa using congrArg Complex.re hd
    have h2 : -q.im = a * d.im := by simpa using congrArg Complex.im hd
    have h3 : S ^ 2 - N ^ 2 = a * (S + N) := by rw [← hS]; ring
    rw [h3, normSq_apply]
    simp only [S, N, dot, ofReal_re, ofReal_im]
    linear_combination (D.u₁ + q.re) * h1 + q.im * h2
  have hdiff' : normSq ((D.u₁ : ℂ) - x) - normSq p = (S + ζ) ^ 2 - dot p d ^ 2 := by
    rw [normSq_frame _ hn, normSq_frame p hn, hup', htan]; ring
  rw [hdiff'] at hm hell
  rw [Data.ρSteady, hdiff] at hmass
  rw [hdiff] at hbase
  have hple : dot p d ^ 2 ≤ normSq p := by
    rw [normSq_frame p hn]; nlinarith [sq_nonneg (dot p (-I * d))]
  have key := normal_shock_lt (half_pos D.γ_sub_pos) D.ρ₁_pos hN (by linarith) hζ
    hbase (by rw [hk]; exact hmass) (hple.trans_lt hell) (by rw [hk, hm, hup'])
  have e : dot (p + x - q) d = dot p d - ζ - N := by
    simp only [ζ, N, dot, add_re, add_im, sub_re, sub_im]; ring
  rw [e] at t3
  linarith

/-! ### The foot of the shock, the axis and the vertex -/

theorem P₂_mem_closure : F.P₂ ∈ closure F.Γshock := by
  rw [F.σ_image, ← F.σ_one]
  refine (F.σ_cont 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self |>.mem_closure_image ?_
  rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one

theorem P₁_mem_closure : F.P₁ ∈ closure F.Γshock := by
  rw [F.σ_image, ← F.σ_zero]
  refine (F.σ_cont 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self |>.mem_closure_image ?_
  rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one

/-- `ϕ = ϕ₁` on the closure of the shock. -/
theorem eq_of_closure {x : ℂ} (hx : x ∈ closure F.Γshock) : F.φ x = D.φ₁ x := by
  have hsub : F.Γshock ⊆ closure F.Ω := fun y hy => F.shock_closure hy
  have hxc : x ∈ closure F.Ω := closure_minimal hsub isClosed_closure hx
  have : (𝓝[F.Γshock] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 := ((F.φ_cont x hxc).mono hsub).tendsto
  have h2 := ((hasDeriv_φ₁ (D := D) x).continuousAt.continuousWithinAt (s := F.Γshock)).tendsto
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (F.shock_eq y hy).symm

/-- The gradient jump `Dϕ₁ - Dϕ`, the latter from inside. -/
noncomputable def jump (x : ℂ) : ℂ := (D.u₁ : ℂ) - x - F.V x

/-- A chord of the shock is perpendicular to the gradient jump at a point between its ends. -/
theorem chord {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Ioo a b, dot (F.σ b - F.σ a) (F.jump (F.σ c)) = 0 := by
  have hsub : ∀ t ∈ Ioo a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have hcont := F.σ_cont.mono (Icc_subset_Icc ha hb)
  have hre : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (F.σ t).re) (deriv F.σ t).re t := by
    intro t ht
    obtain ⟨σ', -, h, -⟩ := F.σ_deriv t (hsub t ht)
    rw [h.deriv]
    exact reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (F.σ t).im) (deriv F.σ t).im t := by
    intro t ht
    obtain ⟨σ', -, h, -⟩ := F.σ_deriv t (hsub t ht)
    rw [h.deriv]
    exact imCLM.hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨c, hc, hc'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hab
    (continuous_re.comp_continuousOn hcont) hre _ _ (continuous_im.comp_continuousOn hcont) him
  refine ⟨c, hc, ?_⟩
  obtain ⟨σ', hne, h, hperp⟩ := F.σ_deriv c (hsub c hc)
  rw [h.deriv] at hc'
  have hx : F.σ c ∈ F.Γshock := by rw [F.σ_image]; exact ⟨c, hsub c hc, rfl⟩
  have hn := F.ν_unit _ hx
  have htan := F.shock_tangential hx
  replace hc' : (F.σ b - F.σ a).im * σ'.re = (F.σ b - F.σ a).re * σ'.im := hc'
  simp only [jump]
  generalize F.σ b - F.σ a = Δ at *
  generalize F.ν (F.σ c) = n at *
  rw [normSq_apply] at hn
  -- the chord is parallel to the tangent `σ'`, so perpendicular to the normal
  have h1 : dot Δ n * σ'.re = 0 := by
    simp only [dot] at hperp ⊢
    linear_combination n.im * hc' + Δ.re * hperp
  have h2 : dot Δ n * σ'.im = 0 := by
    simp only [dot] at hperp ⊢
    linear_combination (-n.re) * hc' + Δ.im * hperp
  have h3 : dot Δ n = 0 := by
    by_contra h0
    exact hne (Complex.ext ((mul_eq_zero.1 h1).resolve_left h0) ((mul_eq_zero.1 h2).resolve_left h0))
  -- and the jump is parallel to the normal
  simp only [dot, mul_re, mul_im, neg_re, neg_im, I_re, I_im, sub_re, sub_im, ofReal_re,
    ofReal_im] at htan h3 ⊢
  generalize F.V (F.σ c) = p at *
  generalize F.σ c = x at *
  linear_combination ((D.u₁ - x.re - p.re) * n.re + (0 - x.im - p.im) * n.im) * h3
    + (Δ.im * n.re - Δ.re * n.im) * htan
    - (Δ.re * (D.u₁ - x.re - p.re) + Δ.im * (0 - x.im - p.im)) * hn

/-- **Directions of the shock at its ends.** At an endpoint `P = P₁` or `P₂` the shock has a limiting
direction perpendicular to the gradient jump at `P`. No regularity of the shock at `P` is used. -/
theorem end_direction {a : ℝ} (ha : a = 0 ∨ a = 1) (hP : F.σ a ∉ F.Γshock) :
    ∃ e : ℂ, e ≠ 0 ∧ e ∈ posTangentConeAt F.Γshock (F.σ a) ∧ dot e (F.jump (F.σ a)) = 0 := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, F.σ t ∈ F.Γshock := fun t ht => by
    rw [F.σ_image]; exact ⟨t, ht, rfl⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
  -- parameters tending to `a`
  let t : ℕ → ℝ := fun n => a + (1 / 2 - a) * (1 / ((n : ℝ) + 1))
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
    rcases ha with rfl | rfl <;> constructor <;> simp only [t] <;> linarith
  have htlim : Tendsto t atTop (𝓝 a) := by
    have := (hlim0.const_mul (1 / 2 - a)).const_add a
    simpa [t] using this
  have hch : ∀ n, ∃ c ∈ Ioo (0 : ℝ) 1, |c - a| ≤ |t n - a| ∧
      dot (F.σ (t n) - F.σ a) (F.jump (F.σ c)) = 0 := by
    intro n
    have h1 := ht n
    rcases ha with rfl | rfl
    · obtain ⟨c, hc, h⟩ := F.chord le_rfl h1.1 h1.2.le
      refine ⟨c, ⟨hc.1, hc.2.trans h1.2⟩, ?_, h⟩
      rw [sub_zero, sub_zero, abs_of_pos hc.1, abs_of_pos h1.1]; exact hc.2.le
    · obtain ⟨c, hc, h⟩ := F.chord h1.1.le h1.2 le_rfl
      refine ⟨c, ⟨h1.1.trans hc.1, hc.2⟩, ?_, ?_⟩
      · rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by linarith [h1.2])]; linarith [hc.1]
      · simp only [dot, sub_re, sub_im] at h ⊢; linarith
  choose c hcI hca hc using hch
  have hclim : Tendsto c atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero] at htlim ⊢
    exact squeeze_zero (fun _ => dist_nonneg) hca htlim
  have hσ : ∀ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (0 : ℝ) 1) → Tendsto s atTop (𝓝 a) →
      Tendsto (fun n => F.σ (s n)) atTop (𝓝 (F.σ a)) := fun s hs hl =>
    (F.σ_cont a haI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hs n)⟩)
  obtain ⟨e, he0, he, k, hk, hke⟩ := exists_direction (fun n => hmem _ (ht n)) (hσ t ht htlim)
    (fun n h => hP (h ▸ hmem _ (ht n)))
  refine ⟨e, he0, he, ?_⟩
  have hPc : F.σ a ∈ closure F.Ω := by
    refine isClosed_closure.mem_of_tendsto (hσ t ht htlim)
      (Eventually.of_forall fun n => F.shock_closure (hmem _ (ht n)))
  have hJ : ContinuousOn F.jump (closure F.Ω) := by
    have := F.V_cont; unfold jump; fun_prop
  have hJl : Tendsto (fun n => F.jump (F.σ (c (k n)))) atTop (𝓝 (F.jump (F.σ a))) :=
    (hJ _ hPc).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hσ c hcI hclim).comp hk.tendsto_atTop,
        Eventually.of_forall fun n => F.shock_closure (hmem _ (hcI _))⟩)
  have h1 := ((continuous_re.tendsto _).comp hke).mul ((continuous_re.tendsto _).comp hJl)
  have h2 := ((continuous_im.tendsto _).comp hke).mul ((continuous_im.tendsto _).comp hJl)
  refine tendsto_nhds_unique (h1.add h2) (tendsto_const_nhds.congr fun n => ?_)
  have h3 := hc (k n)
  simp only [Function.comp_apply, dot, real_smul, re_ofReal_mul, im_ofReal_mul] at h3 ⊢
  linear_combination (-(‖F.σ (t (k n)) - F.σ a‖⁻¹)) * h3

/-- A linear condition on `Dϕ` on an open segment holds at its endpoints. -/
theorem V_of_openSegment {a b n x : ℂ} (hsub : segment ℝ a b ⊆ closure F.Ω)
    (h : ∀ y ∈ openSegment ℝ a b, dot (F.V y) n = 0) (hx : x ∈ segment ℝ a b) :
    dot (F.V x) n = 0 := by
  rw [← closure_openSegment] at hx
  have hs : openSegment ℝ a b ⊆ closure F.Ω := (openSegment_subset_segment _ _ _).trans hsub
  have hxc : x ∈ closure F.Ω := closure_minimal hs isClosed_closure hx
  have : (𝓝[openSegment ℝ a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 := (F.V_cont x hxc).mono hs
  have h2 : ContinuousWithinAt (fun y => dot (F.V y) n) (openSegment ℝ a b) x := by
    unfold dot
    exact ((continuous_re.continuousAt.comp_continuousWithinAt h1).mul_const _).add
      ((continuous_im.continuousAt.comp_continuousWithinAt h1).mul_const _)
  refine tendsto_nhds_unique h2.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h y hy).symm

theorem V_im_sym {x : ℂ} (hx : x ∈ segment ℝ F.P₂ 0) : (F.V x).im = 0 := by
  have := F.V_of_openSegment (n := I) (fun y hy => F.sym_closure hy)
    (fun y hy => by simp [dot, F.slip_sym y hy]) hx
  simpa [dot] using this

/-- **Step 5.** No minimum at `P₂`. -/
theorem no_min_P₂ (hu : D.c₁sq < D.u₁ ^ 2) {q : ℂ} (hq : 0 < q.im)
    (hmin : ∀ y ∈ closure F.Ω, F.cmp q F.P₂ ≤ F.cmp q y) : False := by
  have hP := F.P₂_closure
  have him := F.V_im_sym (left_mem_segment ℝ F.P₂ 0)
  have hφ := F.eq_of_closure F.P₂_mem_closure
  have h2 := F.P₂_im
  have h1 := F.P₂_re
  have hu1 := D.u₁_pos
  obtain ⟨e, he0, he, hj⟩ := F.end_direction (Or.inr rfl) (by
    rw [F.σ_one]
    intro h
    have := (F.shock_Lam h).1
    linarith)
  rw [F.σ_one] at he hj
  have himpos : 0 ≤ e.im := by
    have := dot_nonneg_of_direction (a := I) he (fun y hy => by
      have := (F.shock_Lam hy).1
      simp [dot, h2]; linarith)
    simpa [dot] using this
  simp only [jump, dot, him, h2, sub_re, sub_im, ofReal_re, ofReal_im] at hj
  have hell := F.elliptic _ hP F.P₂_not_sonic
  rw [hφ, D.cSq_of_eq] at hell
  have hre : e.re = 0 := by
    have hne : (F.V F.P₂).re - (D.u₁ - F.P₂.re) ≠ 0 := by
      intro h
      have hV : (F.V F.P₂).re = D.u₁ - F.P₂.re := by linarith
      simp only [normSq_apply, him, h2, hV, sub_re, sub_im, ofReal_re, ofReal_im] at hell
      nlinarith
    have : ((F.V F.P₂).re - (D.u₁ - F.P₂.re)) * e.re = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hne
  have hepos : 0 < e.im := by
    refine lt_of_le_of_ne himpos fun h => he0 (Complex.ext hre h.symm)
  have hd := F.min_along_shock hφ hmin he
  simp only [dot, sub_re, sub_im, ofReal_im, hre] at hd
  nlinarith

/-- **Step 6.** No minimum at the vertex. -/
theorem no_min_vertex (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ y ∈ closure F.Ω, F.cmp (s * wedgeDir θ) 0 ≤ F.cmp (s * wedgeDir θ) y) : False := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have h1 := F.V_im_sym (right_mem_segment ℝ F.P₂ 0)
  have h2 := F.V_of_openSegment (n := wedgeNormal θ) (fun y hy => F.wedge_closure hy)
    F.slip_wedge (left_mem_segment ℝ (0 : ℂ) (F.T₄ * wedgeDir θ))
  have h3 : (F.V 0).re = 0 := by
    simp only [dot, h1, wedgeNormal, zero_mul, add_zero] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · linarith
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have h0c := F.wedge_closure (left_mem_segment ℝ (0 : ℂ) (F.T₄ * wedgeDir θ))
  have h0s : (0 : ℂ) ∉ insert F.P₁ (insert F.P₂ F.Γshock) ∪ F.Γsonic := by
    have hns : (0 : ℂ) ∉ F.Γsonic := fun h =>
      Set.disjoint_left.1 F.sonic_sym h (right_mem_segment _ _ _)
    rintro ((h | h | h) | h)
    · exact hns (h ▸ F.P₁_mem)
    · have := F.P₂_re; rw [← h] at this; simp at this
    · have := (F.shock_Lam h).1; simp at this
    · exact hns h
  have hconv : Convex ℝ (Lam θ) := by
    have h : Lam θ = {y | 0 < dot I y} ∩ {y | 0 < dot (wedgeNormal θ) y} := by
      ext y; simp [Lam, dot]
    rw [h]; exact (convex_halfPlane _ _).inter (convex_halfPlane _ _)
  -- near the vertex `Ω` is the sector `Λ`
  have hsec := mem_of_convex F.isOpen hconv F.subset_Lam h0c (by
    filter_upwards [(F.isCompact_shock.isClosed.union F.sonic_closed).isOpen_compl.mem_nhds h0s]
      with y hy hyf hyL
    rw [F.frontier_eq] at hyf
    rcases hyf with ((h | h) | h) | h
    · exact hy (Or.inl (Or.inr (Or.inr h)))
    · exact hy (Or.inr h)
    · obtain ⟨t, -, rfl⟩ := F.mem_wedge h
      exact absurd hyL.2 (by rw [dot_normal_dir]; exact lt_irrefl _)
    · obtain ⟨a, b, -, -, -, rfl⟩ := h
      exact absurd hyL.1 (by simp [F.P₂_im]))
  have hsc := Real.sin_sq_add_cos_sq θ
  have h4 := F.min_direction (e := wedgeDir θ + wedgeNormal θ) h0c hmin (by
    filter_upwards [(line_tendsto 0 (wedgeDir θ + wedgeNormal θ)).eventually hsec,
      self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    refine ht ⟨?_, ?_⟩
    · simp only [zero_add, real_smul, im_ofReal_mul, add_im, wedgeDir, wedgeNormal]
      positivity
    · have : dot (wedgeNormal θ) (0 + t • (wedgeDir θ + wedgeNormal θ)) = t := by
        simp only [zero_add, dot, real_smul, re_ofReal_mul, im_ofReal_mul, add_re, add_im, wedgeDir,
          wedgeNormal]
        linear_combination t * hsc
      rw [this]; exact ht0')
  have e : dot (F.V 0 + 0 - s * wedgeDir θ) (wedgeDir θ + wedgeNormal θ) = -s := by
    simp only [dot, add_re, add_im, sub_re, sub_im, h1, h3, re_ofReal_mul, im_ofReal_mul,
      wedgeDir, wedgeNormal, zero_re, zero_im]
    linear_combination (-s) * hsc
  rw [e] at h4
  linarith

/-- **Step 3.** No minimum in the relative interior of the axis segment. -/
theorem no_min_sym (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) {q x : ℂ} (hq : 0 < q.im)
    (hx : x ∈ openSegment ℝ F.P₂ 0)
    (hmin : ∀ y ∈ closure F.Ω, F.cmp q x ≤ F.cmp q y) : False := by
  have hxs := openSegment_subset_segment _ _ _ hx
  have hxc := F.sym_closure hxs
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsym_im : ∀ y ∈ segment ℝ F.P₂ 0, y.im = 0 := by
    rintro y ⟨a, b, -, -, -, rfl⟩; simp [F.P₂_im]
  have him := hsym_im x hxs
  have hre : x.re < 0 ∧ x ≠ F.P₂ := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have := F.P₂_re
    refine ⟨by simp; nlinarith, fun h => ?_⟩
    have h' := congrArg Complex.re h
    simp at h'
    nlinarith
  have hcl : IsClosed (insert F.P₁ (insert F.P₂ F.Γshock) ∪ F.Γsonic ∪
      segment ℝ 0 (F.T₄ * wedgeDir θ : ℂ)) :=
    (F.isCompact_shock.isClosed.union F.sonic_closed).union (isClosed_segment _ _)
  have hnot : x ∉ insert F.P₁ (insert F.P₂ F.Γshock) ∪ F.Γsonic ∪
      segment ℝ 0 (F.T₄ * wedgeDir θ : ℂ) := by
    have hns : x ∉ F.Γsonic := fun h => Set.disjoint_left.1 F.sonic_sym h hxs
    rintro (((h | h | h) | h) | h)
    · exact hns (h ▸ F.P₁_mem)
    · exact hre.2 h
    · have := (F.shock_Lam h).1; linarith
    · exact hns h
    · obtain ⟨t, ht, rfl⟩ := F.mem_wedge h
      have h1 := hre.1
      have h2 := mul_nonneg (mul_nonneg ht.1 F.T₄_pos.le) hcos.le
      rw [re_ofReal_mul] at h1
      exact absurd h1 (not_lt.2 h2)
  have hcone : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • I ∈ F.Ω := by
    refine normal_into F.isOpen normSq_I hxc
      (fun y hy => by simpa [dot, him] using (F.subset_Lam hy).1) ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with y hy hyf
    rw [F.frontier_eq] at hyf
    rcases hyf with ((h | h) | h) | h
    · exact absurd (Or.inl (Or.inl (Or.inr (Or.inr h)))) hy
    · exact absurd (Or.inl (Or.inr h)) hy
    · exact absurd (Or.inr h) hy
    · simp [dot, him, hsym_im y h]
  have hd := F.min_direction hxc hmin hcone
  simp [dot, F.slip_sym x hx, him] at hd
  linarith

end FlowCore

theorem Data.ξ₀_pos (D : Data) : 0 < D.ξ₀ := by
  have h1 := D.mass
  have h2 := D.ρ₀_lt
  have h3 := mul_pos D.ρ₁_pos D.u₁_pos
  have : 0 < (D.ρ₁ - D.ρ₀) * D.ξ₀ := by nlinarith
  exact (pos_iff_pos_of_mul_pos this).1 (by linarith)

namespace DetachedReflection
variable {D : Data} {θ : ℝ} (R : DetachedReflection D θ)

/-- **Step 7.** No minimum with `u < 0` on `Γsonic`. -/
theorem no_min_sonic (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) {s : ℝ} (hs : 0 < s)
    (hq : D.IsShockState (s * wedgeDir θ)) {x : ℂ} (hx : x ∈ R.Γsonic)
    (hneg : R.cmp (s * wedgeDir θ) x < 0)
    (hmin : ∀ y ∈ closure R.Ω, R.cmp (s * wedgeDir θ) x ≤ R.cmp (s * wedgeDir θ) y) :
    False := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq θ
  obtain ⟨-, hs1⟩ := FlowCore.q_facts hs hq
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = D.ξ₀ / Real.cos θ := ⟨_, rfl⟩
  have hT₀pos : 0 < T₀ := hT₀ ▸ div_pos D.ξ₀_pos hcos
  have hξ : D.ξ₀ = T₀ * Real.cos θ := by rw [hT₀]; field_simp
  have hP₀ : D.P₀ θ = (T₀ : ℝ) * wedgeDir θ := by rw [Data.P₀, hT₀]
  have hpos : 0 < T₀ * (D.u₁ * Real.cos θ - s) := mul_pos hT₀pos (by linarith)
  -- `u` where `ϕ = ϕ₂`
  have hval : ∀ y, R.φ y = D.φ₂ θ R.q₂ y → R.cmp (s * wedgeDir θ) y =
      (R.q₂ - s) * (dot (wedgeDir θ) y - T₀) + T₀ * (D.u₁ * Real.cos θ - s) := by
    intro y hy
    simp only [FlowCore.cmp, hy, Data.φ₂, Data.φ₁, hP₀, dot, sub_re, sub_im,
      re_ofReal_mul, im_ofReal_mul, wedgeDir, map_zero, zero_re, hξ]
    linear_combination (-(R.q₂ * T₀)) * hsc
  have hst := R.state₂
  rw [← hT₀] at hst
  rcases hst with ⟨hsup, ⟨α₁, hα₁, harc, hP₁⟩, hφ⟩ | ⟨hS, hφ⟩
  · have hT : ∀ α, dot (wedgeDir θ) (sonicPt θ R.q₂ R.c₂ α) = R.q₂ + R.c₂ * Real.cos α := by
      intro α
      simp only [dot, sonicPt, wedgeDir, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
        Real.cos_add, Real.sin_add]
      linear_combination (R.q₂ + R.c₂ * Real.cos α) * hsc
    have hc₂ := R.c₂_pos
    have hx' := hx
    rw [harc] at hx'
    obtain ⟨α, hα, rfl⟩ := hx'
    have hu1 := hval _ (hφ _ hx).1
    rw [hT] at hu1
    have hcosle : R.c₂ * Real.cos α ≤ R.c₂ := mul_le_of_le_one_right hc₂.le (Real.cos_le_one _)
    have hqs : s < R.q₂ := by
      by_contra h
      push Not at h
      have : 0 ≤ (R.q₂ - s) * (R.q₂ + R.c₂ * Real.cos α - T₀) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    -- `P₁` is a minimum point as well
    have hu2 := hval _ (hφ _ R.P₁_mem).1
    have hcosα : Real.cos α₁ ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα.1 hα₁.2.le hα.2
    have hP₁min : ∀ y ∈ closure R.Ω, R.cmp (s * wedgeDir θ) R.P₁ ≤ R.cmp (s * wedgeDir θ) y := by
      intro y hy
      refine le_trans ?_ (hmin y hy)
      rw [hu2, hu1, hP₁, hT]
      have : R.c₂ * Real.cos α₁ ≤ R.c₂ * Real.cos α := by gcongr
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ R.q₂ - s)
      linarith
    obtain ⟨e, he0, he, hj⟩ := R.end_direction (Or.inl rfl) (by
      rw [R.σ_zero]; exact fun h => R.shock_not_sonic h R.P₁_mem)
    rw [R.σ_zero] at he hj
    have hre : e.re ≤ 0 := by
      have := dot_nonneg_of_direction (a := -1) he (fun y hy => by
        have := R.shock_left y hy
        simp [dot]; linarith)
      simpa [dot] using this
    have hd := R.min_along_shock (R.eq_of_closure R.P₁_mem_closure) hP₁min he
    rw [FlowCore.jump, (hφ _ R.P₁_mem).2] at hj
    simp only [dot, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, wedgeDir,
      ofReal_re, ofReal_im] at hj hd
    have hd' : 0 ≤ Real.cos θ * e.re + Real.sin θ * e.im := by
      have : 0 ≤ (R.q₂ - s) * (Real.cos θ * e.re + Real.sin θ * e.im) := by linarith
      by_contra h
      push Not at h
      nlinarith
    have hq₂ : 0 < R.q₂ := hs.trans hqs
    have hB : 0 < R.q₂ * Real.sin θ := mul_pos hq₂ hsin
    have hA : (D.u₁ - R.q₂ * Real.cos θ) * e.re = R.q₂ * Real.sin θ * e.im := by linarith
    have h5 : 0 ≤ D.u₁ * Real.sin θ * e.re := by
      have h6 := mul_nonneg hB.le hd'
      have h7 : R.q₂ * Real.sin θ * (Real.cos θ * e.re + Real.sin θ * e.im)
          = Real.sin θ * (D.u₁ * e.re) := by
        linear_combination (-Real.sin θ) * hA
      rw [h7] at h6
      linarith
    have h8 : e.re = 0 := by
      refine le_antisymm hre ?_
      by_contra h
      push Not at h
      have := mul_neg_of_pos_of_neg (mul_pos D.u₁_pos hsin) h
      linarith
    have h9 : e.im = 0 := by
      rw [h8, mul_zero] at hA
      exact (mul_eq_zero.1 hA.symm).resolve_left hB.ne'
    exact he0 (Complex.ext h8 h9)
  · rw [hS] at hx
    obtain rfl : x = D.P₀ θ := hx
    have h1 := hval _ hφ
    have h2 : dot (wedgeDir θ) (D.P₀ θ) = T₀ := by
      simp only [dot, hP₀, re_ofReal_mul, im_ofReal_mul, wedgeDir]
      linear_combination T₀ * hsc
    rw [h2, sub_self, mul_zero, zero_add] at h1
    linarith

end DetachedReflection

/-- **No detached regular reflection when a steady shock with downstream velocity along the wedge
exists.** `γ > 1`, `ρ₁ > ρ₀ > 0`, `u₁ > c₁`, `0 < θ < π/2`. -/
theorem no_detachedReflection (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (hq : ∃ s : ℝ, 0 < s ∧ D.IsShockState (s * wedgeDir θ)) :
    IsEmpty (DetachedReflection D θ) := by
  refine ⟨fun R => ?_⟩
  obtain ⟨s, hs, hq⟩ := hq
  obtain ⟨hs1, -⟩ := FlowCore.q_facts hs hq
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set q : ℂ := s * wedgeDir θ with hqdef
  have hqim : 0 < q.im := by simpa [hqdef, wedgeDir] using mul_pos hs hsin
  have hqre : q.re = s * Real.cos θ := by simp [hqdef, wedgeDir]
  have hqn : dot q (wedgeNormal θ) = 0 := by
    simp [hqdef, dot, wedgeDir, wedgeNormal]; ring
  obtain ⟨y, hy, hmin⟩ := R.exists_min_rest hqn
  have hneg : R.cmp q y < 0 := by
    refine (hmin _ R.P₂_closure).trans_lt ?_
    rw [R.cmp_of_eq q (R.eq_of_closure R.P₂_mem_closure)]
    simp only [dot, sub_re, sub_im, ofReal_re, ofReal_im, R.P₂_im, mul_zero, add_zero, hqre]
    exact mul_neg_of_pos_of_neg (by linarith) R.P₂_re
  have hsym : ∀ z ∈ segment ℝ R.P₂ 0, z = y → False := by
    rintro z hz rfl
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact R.no_min_P₂ hu hqim hmin
    · exact R.no_min_vertex hθ0 hθ1 hs hmin
    · exact R.no_min_sym hθ0 hθ1 hqim hz hmin
  rcases hy with ((rfl | rfl | h) | h) | h
  · exact R.no_min_sonic hθ0 hθ1 hs hq R.P₁_mem hneg hmin
  · exact R.no_min_P₂ hu hqim hmin
  · exact R.no_min_shock hq h hneg hmin
  · exact R.no_min_sonic hθ0 hθ1 hs hq h hneg hmin
  · exact hsym y h rfl

/-- **No detached reflection up to `θ_s`.** For `u₁ > c₁` and `0 < θ ≤ θ_s`, `θ < π/2`, there is no detached regular
reflection. -/
theorem theorem4 (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (hθ : θ ≤ D.θs) : IsEmpty (DetachedReflection D θ) :=
  no_detachedReflection D hu hθ0 hθ1 (D.exists_shockState hθ0 hθ)

end DetachedShock
