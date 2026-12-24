import CriticalAngle.WeakEq
import MachBound.Main

/-! # The bound for the Mach number near `P₃`

Proved here: `UniformEllipticity`, from `uniformEllipticity_of_inputs`. Its seven new hypotheses follow from the
definition of an admissible solution and, for the upper bound of the density, from `lipschitz`. The density
bounds are [B] Lemma 9.1.4 near `P₃`; they need no hypothesis of their own. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock MachBound

variable {D : Data} {θ : ℝ} {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}

/-- The sonic arc, or `P₀`, is far from the vertex. -/
theorem sonic_far (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (R : Admissible D θ) {m : ℝ} (hmT : m ≤ T₁ R) {y : ℂ}
    (hy : y ∈ R.Γsonic) : min m D.ξ₀ ≤ ‖y‖ := by
  rcases R.state₂ with ⟨-, ⟨α₁, hα₁, hΓ, hP₁⟩, -⟩ | ⟨hΓ, -⟩
  · rw [hΓ] at hy
    obtain ⟨α, hα, rfl⟩ := hy
    have hTα : ∀ α, dot (wedgeDir θ) (sonicPt θ R.q₂ R.c₂ α) = R.q₂ + R.c₂ * Real.cos α := by
      intro α
      simp only [sonicPt, dot, wedgeDir, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
        Real.cos_add, Real.sin_add]
      linear_combination (R.q₂ + R.c₂ * Real.cos α) * Real.sin_sq_add_cos_sq θ
    have h2 : m ≤ R.q₂ + R.c₂ * Real.cos α₁ := by rw [← hTα, ← hP₁]; exact hmT
    have h3 : Real.cos α₁ ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα.1 hα₁.2.le hα.2
    have h4 := mul_le_mul_of_nonneg_left h3 R.c₂_pos.le
    have h5 := (le_abs_self _).trans (abs_dot_dir_le θ (sonicPt θ R.q₂ R.c₂ α))
    rw [hTα] at h5
    exact (min_le_left _ _).trans (by linarith)
  · rw [hΓ] at hy
    rw [mem_singleton_iff.1 hy]
    have := dist_P₀ (D := D) (cos_pos_of hθ).ne' 0
    rw [dist_self, sub_zero, dist_zero_left] at this
    exact (min_le_right _ _).trans this

/-- A point of `region F` near the vertex, folded up, is not on the sonic arc. -/
theorem region_not_sonic (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) (fold x) < T₁ R) (h : x ∈ region F) : fold x ∉ R.Γsonic := by
  rcases region_cases hθ hF hg hx h with ⟨-, h1⟩ | ⟨h0, h1, h2⟩
  · intro hs
    have h3 : fold x ∈ frontier R.Ω := by rw [R.frontier_eq]; exact Or.inl (Or.inl (Or.inr hs))
    exact h3.2 (by rwa [R.isOpen.interior_eq])
  · rw [fold_of_nonneg h0.ge]
    exact fun hs => Set.disjoint_left.1 R.sonic_sym hs (sym_mem h0 h1 h2)

/-- Near the vertex the upper half region is `Ω`. -/
theorem nhds_upper (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) x < T₁ R) : 𝓝[upperR F] x = 𝓝[R.Ω] x := by
  have hT : Continuous fun y => dot (wedgeDir θ) y := by
    simp only [dot_dir]; fun_prop
  refine nhdsWithin_eq_iff_eventuallyEq.2 ?_
  filter_upwards [hT.continuousAt.eventually_lt_const hx] with y hy
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have hi : 0 < y.im := h.2
    have hf := fold_of_nonneg hi.le
    rcases region_cases hθ hF hg (by rwa [hf]) h.1 with ⟨-, h1⟩ | ⟨h0, -⟩
    · rwa [hf] at h1
    · exact absurd h0 hi.ne'
  · obtain ⟨hi, hn⟩ := R.subset_Lam h
    have hf := fold_of_nonneg (le_of_lt hi)
    have hr := hg.right y h
    refine ⟨(region_iff hθ hF hg (by rwa [hf])).2 ?_, hi⟩
    rw [hf]
    exact ⟨hn, hr, ((hg.Om y ⟨hr, hy⟩).1 h).2⟩

/-- Limits of `Dφ` from the upper half region are the values of `V`. -/
theorem limit_eq (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x p : ℂ}
    (hx : dot (wedgeDir θ) x < T₁ R) (hcl : x ∈ closure R.Ω)
    (h : Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p)) : p = R.V x := by
  have hT : Continuous fun y => dot (wedgeDir θ) y := by
    simp only [dot_dir]; fun_prop
  have hev : ∀ᶠ y in 𝓝[upperR F] x, grad F.φ y = R.V y := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hT.continuousAt.eventually_lt_const hx)] with y h1 h2
    have hi : 0 < y.im := h1.2
    have hf := fold_of_nonneg hi.le
    rw [(potential_facts hθ hF hg (by rwa [hf]) h1.1).2, reflV, ite_eq_left hi.le, hf]
  have h1 := h.congr' hev
  rw [nhds_upper hθ hF hg hx] at h1
  have : (𝓝[R.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique h1 ((R.V_cont x hcl).mono subset_closure)

/-- `ϕ ≤ ϕ₁` on the closure of `Ω`. -/
theorem le_φ₁ (R : Admissible D θ) {x : ℂ} (hx : x ∈ closure R.Ω) : R.φ x ≤ D.φ₁ x := by
  have hc : Continuous D.φ₁ := by unfold Data.φ₁; fun_prop
  have : (𝓝[R.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine le_of_tendsto_of_tendsto ((R.φ_cont x hx).mono subset_closure).tendsto
    ((hc.tendsto x).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (R.between y hy).2

/-- `|ϕ| ≤ C` on the closure of `Ω`. -/
theorem abs_le_closure {C : ℝ} (H : ∀ x ∈ R.Ω, |R.φ x| ≤ C) {x : ℂ} (hx : x ∈ closure R.Ω) :
    |R.φ x| ≤ C := by
  have : (𝓝[R.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine le_of_tendsto ((R.φ_cont x hx).mono subset_closure).tendsto.abs ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact H y hy

/-- The first bound of [B] (9.1.6): `c² ≥ 2c₁²/(γ+1)` where the flow is subsonic and `ϕ ≤ ϕ₁`. -/
theorem cSq_lower {s : ℝ} {x : ℂ} {z : ℝ} (hs : s ≤ D.cSq s z) (hz : z ≤ D.φ₁ x) :
    2 / (D.γ + 1) * D.c₁sq ≤ D.cSq s z := by
  have h1 := D.γ_sub_pos
  have h2 := D.cSq_of_eq (x := x) s
  have h3 : D.cSq s (D.φ₁ x) ≤ D.cSq s z := by
    simp only [Data.cSq]; nlinarith
  have h4 := normSq_nonneg ((D.u₁ : ℂ) - x)
  have h5 : 0 < D.γ + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h5]
  nlinarith [mul_nonneg h1.le h4, mul_le_mul_of_nonneg_left hs h1.le]

theorem density_input (cited : Cited.Near) (D : Data) (h1 : D.ρ₁ = 1) : DensityBounds D.γ D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  obtain ⟨C, hC, H⟩ := cited.lipschitz D
  have hγ := D.γ_sub_pos
  refine ⟨m, hm, 2 / (D.γ + 1) * D.c₁sq, mul_pos (div_pos two_pos (by linarith)) D.c₁sq_pos,
    D.ρ₀ ^ (D.γ - 1) + (D.γ - 1) * C, fun F hF hr x hx hxm => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hT := T_lt (θ := F.θ) (R := R) hxm (Hm _ hr.1 hr.2.1 R)
  have hcl := region_closure hθ hR hg hT hx
  have hell := R.elliptic _ hcl (region_not_sonic hθ hR hg hT hx)
  rw [(potential_facts hθ hR hg hT hx).2, norm_reflV, hR.potential x, soundSq_eq h1, Complex.sq_norm]
  refine ⟨cSq_lower hell.le (le_φ₁ R hcl), ?_⟩
  have h2 := (abs_le.1 (abs_le_closure (fun y hy => (H _ hθ R y hy y hy).1) hcl)).1
  have h3 := normSq_nonneg (R.V (fold x))
  simp only [Data.cSq]
  nlinarith

theorem elliptic_input (cited : Cited.Near) (D : Data) (h1 : D.ρ₁ = 1) : EllipticEach D.γ D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  refine ⟨m, hm, fun F hF hr x hx hxm => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hT := T_lt (θ := F.θ) (R := R) hxm (Hm _ hr.1 hr.2.1 R)
  have hell := R.elliptic _ (region_closure hθ hR hg hT hx) (region_not_sonic hθ hR hg hT hx)
  rw [(potential_facts hθ hR hg hT hx).2, norm_reflV, hR.potential x, soundSq_eq h1, Complex.sq_norm]
  exact hell.le

theorem below_input (cited : Cited.Near) (D : Data) : BelowIncident D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  refine ⟨m, hm, fun F hF hr x hx hxm => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have h := le_φ₁ R (region_closure hθ hR hg (T_lt hxm (Hm _ hr.1 hr.2.1 R)) hx)
  rw [hR.potential x, Complex.sq_norm]
  simp only [Data.φ₁, normSq_apply, fold, zero_re, zero_im, abs_mul_abs_self] at h ⊢
  linarith

theorem even_input (D : Data) : EvenInAxis (Adm D) := by
  rintro F ⟨-, R, hR⟩ x -
  rw [hR.potential, hR.potential]
  congr 2
  apply Complex.ext <;> simp [fold, WedgeShock.cj]

/-- A point of the shock of `F` in the open upper half plane near the vertex is on the shock of `R`. -/
theorem mem_shock (hθ : F.θ ∈ Ioo D.θd (Real.pi / 2)) {R : Admissible D F.θ} (hR : Unfolds R F)
    (hg : Shape R F g) {x : ℂ} (hx : x ∈ shockSet F) (hi : 0 < x.im) (hT : dot (wedgeDir F.θ) x < T₁ R) :
    x ∈ R.Γshock ∧ dot (wedgeDir F.θ) x ∈ Ioo (T₂ R) (T₁ R) ∧ coordT F.θ x = dot (wedgeDir F.θ) x := by
  obtain ⟨h1, h2⟩ := hx
  have hf := fold_of_nonneg hi.le
  have hT2 : -(F.foot * Real.cos F.θ) = T₂ R := by rw [hR.foot, T₂_eq]; ring
  rw [hT2, coordT_eq] at h1
  rw [coordS_eq, coordT_eq] at h2
  have hs := fold_mem_shock hθ hg ⟨h1, by rwa [hf]⟩ h2
  rw [hf] at h1 hs
  exact ⟨hs, ⟨h1, hT⟩, by rw [coordT_eq, hf]⟩

theorem deriv_shape (hg : Shape R F g) {T : ℝ} (hT : T ∈ Ioo (T₂ R) (T₁ R)) :
    HasDerivAt F.f (deriv g T) T := by
  refine ((hg.smooth.differentiable (by norm_num) T).hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht
  exact hg.eq t ⟨ht.1.le, ht.2⟩

/-- `ClosedRegularity`, from the clauses (8.1.3), (15.1.2) by the extensions of `Regular.lean`. -/
theorem closed_input (cited : Cited.Near) (D : Data) : ClosedRegularity (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  have hξ := D.ξ₀_pos
  refine ⟨min m D.ξ₀, by positivity, fun F hF hr => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hmT := Hm _ hr.1 hr.2.1 R
  have hP : footPt F = R.P₂ := by
    apply Complex.ext
    · simp [footPt, hR.foot]
    · simp [footPt, R.P₂_im]
  have hTx : ∀ x : ℂ, ‖x‖ < min m D.ξ₀ → dot (wedgeDir F.θ) x < T₁ R := fun x hx =>
    ((le_abs_self _).trans (abs_dot_dir_le F.θ x)).trans_lt (hx.trans_le ((min_le_left _ _).trans hmT))
  have hns : ∀ x : ℂ, ‖x‖ < min m D.ξ₀ → x ∉ R.Γsonic := fun x hx hs =>
    absurd (sonic_far hθ R hmT hs) (not_le.2 hx)
  -- from an extension of `R.φ` to one of `F.φ`
  have key : ∀ n : ℕ, ∀ x : ℂ, ‖x‖ < min m D.ξ₀ →
      (∃ k : ℂ → ℝ, ContDiffAt ℝ n k x ∧ ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y) →
      ∃ k, ContDiffAt ℝ n k x ∧ ∀ᶠ y in 𝓝[upperR F] x, k y = F.φ y := by
    rintro n x hx ⟨k, hk, he⟩
    refine ⟨fun y => k y - D.φ₁ 0, hk.sub contDiffAt_const, ?_⟩
    rw [nhds_upper hθ hR hg (hTx x hx)]
    filter_upwards [he.filter_mono (nhdsWithin_mono x subset_closure), self_mem_nhdsWithin] with y h3 h4
    rw [hR.potential, fold_of_nonneg (R.subset_Lam h4).1.le, h3]
  refine ⟨fun x hx hxm h0 h2 h4 => ?_, fun x hx hi hxm => ?_⟩
  · refine key 3 x hxm (smooth_near hθ hg ?_ (hns x hxm) (hP ▸ h2) h0 (fun hs => h4 ?_) (hTx x hxm))
    swap
    · obtain ⟨-, s1, -, s2⟩ := (hR.shock x).1 hs
      refine ⟨?_, s2⟩
      rwa [hR.foot, neg_mul, neg_neg, ← T₂_eq, T₂, ← fold_P₂, ← coordT_eq]
    rw [mem_closure_iff_nhdsWithin_neBot] at hx ⊢
    rwa [← nhds_upper hθ hR hg (hTx x hxm)]
  · obtain ⟨hs, hT, hc⟩ := mem_shock hθ hR hg hx hi (hTx x hxm)
    refine ⟨by rw [hc]; exact (deriv_shape hg hT).differentiableAt, ?_⟩
    exact key 2 x hxm (smooth_shock hg ⟨R.shock_closure hs, hns x hxm,
      fun h => by rw [h, R.P₂_im] at hi; exact lt_irrefl _ hi,
      fun h => by rw [h] at hi; exact lt_irrefl _ hi⟩ hs)

/-- `SlipOnWalls`, from Problem 2.6.1 (iv). -/
theorem slip_input (cited : Cited.Near) (D : Data) : SlipOnWalls (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  have hξ := D.ξ₀_pos
  refine ⟨min m D.ξ₀, by positivity, fun F hF hr => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hmT := Hm _ hr.1 hr.2.1 R
  have hs := sin_pos_of hθ
  have hTx : ∀ x : ℂ, ‖x‖ < min m D.ξ₀ → dot (wedgeDir F.θ) x < T₁ R := fun x hx =>
    ((le_abs_self _).trans (abs_dot_dir_le F.θ x)).trans_lt (hx.trans_le ((min_le_left _ _).trans hmT))
  refine ⟨fun x hi hS hxm p hp => ?_, fun t ht1 ht2 htm p hp => ?_⟩
  · rw [coordS_eq, fold_of_nonneg hi.le] at hS
    -- `x = T (cos θ, sin θ)` with `0 < T < T₄`
    set T := dot (wedgeDir F.θ) x with hTdef
    have hxT : x = T * wedgeDir F.θ := by
      rw [dot_nor] at hS
      rw [hTdef, dot_dir]
      have h1 := Real.sin_sq_add_cos_sq F.θ
      apply Complex.ext
      · simp only [wedgeDir, re_ofReal_mul]
        linear_combination (-x.re) * h1 - Real.sin F.θ * hS
      · simp only [wedgeDir, im_ofReal_mul]
        linear_combination (-x.im) * h1 + Real.cos F.θ * hS
    have hT0 : 0 < T := by
      have h1 : x.im = T * Real.sin F.θ := by
        conv_lhs => rw [hxT]
        simp only [wedgeDir, im_ofReal_mul]
      rw [h1] at hi
      exact pos_of_mul_pos_left hi hs.le
    have hT4 : T < R.T₄ := by
      have h1 := sonic_far hθ R hmT R.P₄_mem
      have h2 : ‖(R.T₄ * wedgeDir F.θ : ℂ)‖ = R.T₄ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg R.T₄_pos.le]
        have : ‖wedgeDir F.θ‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
          simp only [wedgeDir]; linarith [Real.sin_sq_add_cos_sq F.θ]
        rw [this, mul_one]
      rw [h2] at h1
      exact ((le_abs_self _).trans (abs_dot_dir_le F.θ x)).trans_lt (hxm.trans_le h1)
    have hseg : x ∈ openSegment ℝ 0 (R.T₄ * wedgeDir F.θ : ℂ) := by
      have h4 := R.T₄_pos
      refine ⟨1 - T / R.T₄, T / R.T₄, sub_pos.2 ((div_lt_one h4).2 hT4), div_pos hT0 h4, by ring, ?_⟩
      rw [smul_zero, zero_add, real_smul, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ h4.ne', ← hxT]
    rw [limit_eq hθ hR hg (hTx x hxm) (R.wedge_closure (openSegment_subset_segment _ _ _ hseg)) hp]
    exact R.slip_wedge x hseg
  · have h2 : R.P₂.re < t := by rw [hR.foot] at ht1; linarith
    have h3 := R.P₂_re
    have hseg : (t : ℂ) ∈ openSegment ℝ R.P₂ 0 := by
      refine ⟨t / R.P₂.re, 1 - t / R.P₂.re, div_pos_of_neg_of_neg ht2 h3, ?_, by ring, ?_⟩
      · rw [sub_pos, div_lt_one_of_neg h3]; exact h2
      · apply Complex.ext
        · simp only [smul_zero, add_zero, smul_re, smul_eq_mul, ofReal_re]; exact div_mul_cancel₀ _ h3.ne
        · simp [R.P₂_im]
    rw [limit_eq hθ hR hg (hTx _ htm) (R.sym_closure (openSegment_subset_segment _ _ _ hseg)) hp]
    exact R.slip_sym _ hseg

/-- The normal of the graph is a multiple of `ν`. -/
theorem graph_normal (hg : Shape R F g) {x : ℂ} (hx : x ∈ R.Γshock) :
    ∃ a : ℝ, wedgeNormal θ - ((deriv g (dot (wedgeDir θ) x) : ℝ) : ℂ) * wedgeDir θ = a * R.ν x := by
  have hν := R.ν_unit x hx
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, R.σ t = x := by rw [R.σ_image] at hx; exact hx
  obtain ⟨σ', h0, hd, hdν⟩ := R.σ_deriv t ht
  have hre : HasDerivAt (fun s => (R.σ s).re) σ'.re t := by
    exact reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him : HasDerivAt (fun s => (R.σ s).im) σ'.im t := by
    exact imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hT : HasDerivAt (fun s => dot (wedgeDir θ) (R.σ s)) (dot (wedgeDir θ) σ') t := by
    simp only [dot_dir]; exact (hre.mul_const _).add (him.mul_const _)
  have hS : HasDerivAt (fun s => dot (wedgeNormal θ) (R.σ s)) (dot (wedgeNormal θ) σ') t := by
    simp only [dot_nor]; exact (hre.mul_const _).neg.add (him.mul_const _)
  have hG := ((hg.smooth.differentiable (by norm_num) (dot (wedgeDir θ) (R.σ t))).hasDerivAt).comp t hT
  have hz : HasDerivAt (fun s => dot (wedgeNormal θ) (R.σ s) - (g ∘ fun s => dot (wedgeDir θ) (R.σ s)) s) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have : R.σ s ∈ R.Γshock := by rw [R.σ_image]; exact ⟨s, hs, rfl⟩
    exact sub_eq_zero.2 ((hg.mem _).1 this).2
  have h1 := (hS.sub hG).unique hz
  set q := deriv g (dot (wedgeDir θ) (R.σ t))
  set n : ℂ := wedgeNormal θ - (q : ℂ) * wedgeDir θ with hn
  have h2 : n.re * σ'.re + n.im * σ'.im = 0 := by
    rw [hn]; simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
    simp only [dot] at h1; linarith
  simp only [dot] at hdν
  rw [normSq_apply] at hν
  set ν := R.ν (R.σ t)
  -- `σ' = b · iν`
  have h3 : n.re * ν.im - n.im * ν.re = 0 := by
    have ha : σ'.re * (n.re * ν.im - n.im * ν.re) = 0 := by
      linear_combination ν.im * h2 - n.im * hdν
    have hb : σ'.im * (n.re * ν.im - n.im * ν.re) = 0 := by
      linear_combination n.re * hdν - ν.re * h2
    by_contra hne
    exact h0 (Complex.ext ((mul_eq_zero.1 ha).resolve_right hne) ((mul_eq_zero.1 hb).resolve_right hne))
  refine ⟨n.re * ν.re + n.im * ν.im, Complex.ext ?_ ?_⟩
  · rw [re_ofReal_mul]; linear_combination (-n.re) * hν + ν.im * h3
  · rw [im_ofReal_mul]; linear_combination (-n.im) * hν - ν.re * h3

/-- `MassFluxOnShock`, from Problem 2.6.1 (ii). -/
theorem flux_input (cited : Cited.Near) (D : Data) (h1 : D.ρ₁ = 1) : MassFluxOnShock D.γ D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  refine ⟨m, hm, fun F hF hr x hx hi hxm p hp => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hT' := T_lt (θ := F.θ) (R := R) hxm (Hm _ hr.1 hr.2.1 R)
  have hf := fold_of_nonneg hi.le
  rw [hf] at hT'
  obtain ⟨hs, hT, hc⟩ := mem_shock hθ hR hg hx hi hT'
  rw [limit_eq hθ hR hg hT' (R.shock_closure hs) hp, hc, (deriv_shape hg hT).deriv, hR.potential, hf,
    dens_eq h1, Complex.sq_norm]
  have hmass := R.shock_mass x hs
  obtain ⟨a, ha⟩ := graph_normal hg hs
  have hdot : ∀ v : ℂ, WedgeShock.dot v (nuV F.θ) - deriv g (dot (wedgeDir F.θ) x) *
      WedgeShock.dot v (tauV F.θ) = a * dot v (R.ν x) := by
    intro v
    have e1 := congrArg re ha
    have e2 := congrArg im ha
    simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, wedgeNormal, wedgeDir] at e1 e2
    simp only [WedgeShock.dot, nuV, tauV, dot, wedgeDir] at e1 e2 ⊢
    linear_combination v.re * e1 + v.im * e2
  rw [hdot, hdot]
  rw [h1, one_mul] at hmass
  linear_combination a * hmass

/-- `UniformEllipticity`: a bound below 1 for the Mach number near `P₃`, uniform in the solution. -/
theorem ellipticity_input (cited : Cited.Near) (D : Data) (h1 : D.ρ₁ = 1) (hu : 1 < D.u₁) :
    UniformEllipticity D.γ D.u₁ (Adm D) D.θd :=
  uniformEllipticity_of_inputs D.one_lt_γ hu D.θd_nonneg (Adm D) (graph_input cited D) (lipschitz_input cited D)
    (regularity_input cited D) (vertex_input cited D) (normal_input cited D h1) (weak_input cited D h1) (trace_input cited D)
    (density_input cited D h1) (elliptic_input cited D h1) (below_input cited D) (closed_input cited D) (slip_input cited D)
    (flux_input cited D h1) (even_input D)

end CriticalAngle
