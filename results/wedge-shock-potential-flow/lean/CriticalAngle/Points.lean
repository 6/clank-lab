import CriticalAngle.Local

/-! # The points `P₂` and `P₃`

Proved here: `VertexIsStagnation`, `NormalShockAtFoot`. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ} {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}

/-- `c²` in the units `ρ₁ = c₁ = 1`, with `ϕ` counted from `ϕ₁(P₃)`. -/
theorem soundSq_eq (h1 : D.ρ₁ = 1) (s z : ℝ) :
    pseudoSoundSq D.γ D.u₁ s (z - D.φ₁ 0) = D.cSq (s ^ 2) z := by
  have hb := D.bernoulli
  rw [h1, Real.one_rpow] at hb
  simp only [pseudoSoundSq, soundSq, Data.cSq, Data.φ₁, normSq_zero, zero_re]
  rw [← hb]; ring

theorem dens_eq (h1 : D.ρ₁ = 1) (s z : ℝ) :
    pseudoDens D.γ D.u₁ s (z - D.φ₁ 0) = D.ρ (s ^ 2) z := by
  rw [pseudoDens, soundSq_eq h1, Data.ρ]

/-- Limits of the reflected gradient at a point of the axis in the closure of `Ω`, where `V` is real. -/
theorem tendsto_grad (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {a : ℂ}
    (ha : a.im = 0) (hcl : a ∈ closure R.Ω) (hT : dot (wedgeDir θ) a < T₁ R) (hV : (R.V a).im = 0) :
    Tendsto (grad F.φ) (𝓝[region F] a) (𝓝 (R.V a)) := by
  have hfa := fold_of_nonneg ha.ge
  have hnear : ∀ᶠ y in 𝓝[region F] a, y ∈ region F ∧ dot (wedgeDir θ) (fold y) < T₁ R := by
    have hc : Continuous fun y => dot (wedgeDir θ) (fold y) := by
      simp only [dot_dir]
      exact ((continuous_re.comp continuous_fold).mul_const _).add
        ((continuous_im.comp continuous_fold).mul_const _)
    have hT' : dot (wedgeDir θ) (fold a) < T₁ R := by rw [hfa]; exact hT
    have := (hc.tendsto a).eventually_lt_const hT'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with y h1 h2
    exact ⟨h1, h2⟩
  have h1 : Tendsto (fun y => R.V (fold y)) (𝓝[region F] a) (𝓝 (R.V a)) := by
    refine Tendsto.comp (R.V_cont a hcl) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (continuous_fold.tendsto a).mono_left (nhdsWithin_le_nhds (s := region F))
      rwa [hfa] at this
    · filter_upwards [hnear] with y hy
      exact region_closure hθ hF hg hy.2 hy.1
  have h2 : Tendsto (fun y => (starRingEnd ℂ) (R.V (fold y))) (𝓝[region F] a) (𝓝 (R.V a)) := by
    have := (continuous_conj.tendsto (R.V a)).comp h1
    rwa [conj_eq_iff_im.2 hV] at this
  have h3 : Tendsto (reflV R) (𝓝[region F] a) (𝓝 (R.V a)) := by
    classical
    unfold reflV
    exact Tendsto.if' h1 h2
  refine h3.congr' ?_
  filter_upwards [hnear] with y hy
  exact (potential_facts hθ hF hg hy.2 hy.1).2.symm

theorem V_vertex (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (R : Admissible D θ) : R.V 0 = 0 := by
  have h1 : (R.V 0).im = 0 := R.V_im_sym (right_mem_segment _ _ _)
  have h2 : dot (R.V 0) (wedgeNormal θ) = 0 :=
    R.V_of_openSegment (fun x hx => R.wedge_closure hx) R.slip_wedge (left_mem_segment _ _ _)
  have h3 : (R.V 0).re * Real.sin θ = 0 := by
    simp only [dot, wedgeNormal, h1] at h2; linarith
  exact Complex.ext ((mul_eq_zero.1 h3).resolve_right (sin_pos_of hθ).ne') h1

/-- `VertexIsStagnation`, from slip on the two walls. -/
theorem vertex_input (cited : Cited.Near) (D : Data) :
    VertexIsStagnation (Adm D) := by
  rintro F ⟨hθ, R, hR⟩ -
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D (σ := F.θ - D.θd) (by linarith [hθ.1])
  have h := tendsto_grad hθ hR hg (a := 0) rfl (R.sym_closure (right_mem_segment _ _ _))
    (by simpa [dot] using hm.trans_le (Hm _ (by linarith) hθ.2 R)) (by rw [V_vertex hθ R]; rfl)
  rwa [V_vertex hθ R] at h

/-- `NormalShockAtFoot`, from the jump conditions and `ν(P₂) = (1,0)`. -/
theorem normal_input (cited : Cited.Near) (D : Data) (h1 : D.ρ₁ = 1) :
    NormalShockAtFoot D.γ D.u₁ (Adm D) := by
  rintro F ⟨hθ, R, hR⟩ -
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hP : footPt F = R.P₂ := by
    apply Complex.ext
    · simp [footPt, hR.foot]
    · simp [footPt, R.P₂_im]
  have hfP := fold_P₂ R
  have hφ : F.φ (footPt F) = R.φ R.P₂ - D.φ₁ 0 := by
    rw [hP, hR.potential, hfP]
  have hφ₁ : R.φ R.P₂ = D.φ₁ R.P₂ := R.eq_of_closure R.P₂_mem_closure
  have him := R.V_im_sym (left_mem_segment ℝ R.P₂ 0)
  refine ⟨?_, R.V R.P₂, ?_, him, ?_⟩
  · rw [hφ, hφ₁, hR.foot]
    simp only [Data.φ₁, normSq_apply, R.P₂_im, zero_re, zero_im]; ring
  · rw [hP]
    exact tendsto_grad hθ hR hg R.P₂_im R.P₂_closure hg.lt him
  · -- mass flux, by continuity along the shock
    have hne : (𝓝[R.Γshock] R.P₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 R.P₂_mem_closure
    have hsub : R.Γshock ⊆ closure R.Ω := fun x hx => R.shock_closure hx
    have lV : Tendsto R.V (𝓝[R.Γshock] R.P₂) (𝓝 (R.V R.P₂)) :=
      (R.V_cont _ R.P₂_closure).mono hsub
    have lφ : Tendsto R.φ (𝓝[R.Γshock] R.P₂) (𝓝 (R.φ R.P₂)) :=
      (R.φ_cont _ R.P₂_closure).mono hsub
    have lν : Tendsto R.ν (𝓝[R.Γshock] R.P₂) (𝓝 1) := by
      have := (R.ν_cont R.P₂ (mem_insert _ _)).mono (subset_insert R.P₂ R.Γshock)
      rw [ContinuousWithinAt, R.ν_P₂] at this; exact this
    have hdot : Continuous fun p : ℂ × ℂ => dot p.1 p.2 := by
      simp only [dot]; fun_prop
    have lρ : Tendsto (fun x => D.ρ (normSq (R.V x)) (R.φ x)) (𝓝[R.Γshock] R.P₂)
        (𝓝 (D.ρ (normSq (R.V R.P₂)) (R.φ R.P₂))) := by
      have hc : Tendsto (fun x => D.cSq (normSq (R.V x)) (R.φ x)) (𝓝[R.Γshock] R.P₂)
          (𝓝 (D.cSq (normSq (R.V R.P₂)) (R.φ R.P₂))) := by
        simp only [Data.cSq]
        exact ((lφ.add (((continuous_normSq.tendsto _).comp lV).div_const 2)).const_mul _).const_sub _
      exact hc.rpow_const (Or.inr (by have := D.γ_sub_pos; positivity))
    have l1 := lρ.mul ((hdot.tendsto _).comp (lV.prodMk_nhds lν))
    have l2 : Tendsto (fun x => D.ρ₁ * dot ((D.u₁ : ℂ) - x) (R.ν x)) (𝓝[R.Γshock] R.P₂)
        (𝓝 (D.ρ₁ * dot ((D.u₁ : ℂ) - R.P₂) 1)) :=
      ((hdot.tendsto _).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub
        (D.u₁ : ℂ) |>.prodMk_nhds lν)).const_mul _
    have h := tendsto_nhds_unique (l1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact R.shock_mass x hx)) l2
    rw [hφ, dens_eq h1, Complex.sq_norm, hR.foot]
    simp only [dot, one_re, one_im, mul_one, mul_zero, add_zero, sub_re, ofReal_re, h1, one_mul] at h
    rw [h]; ring

end CriticalAngle
