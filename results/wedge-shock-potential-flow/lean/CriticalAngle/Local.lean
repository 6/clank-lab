import CriticalAngle.Attach
import CriticalAngle.Regular
import CriticalAngle.Glue

/-! # The reflected potential near the vertex

Proved here: `InteriorRegularity`, `LipschitzBound`. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ} {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}

/-- `region F` near the vertex, in terms of `g`. -/
theorem region_iff (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) (fold x) < T₁ R) :
    x ∈ region F ↔ 0 < dot (wedgeNormal θ) (fold x) ∧ T₂ R < dot (wedgeDir θ) (fold x) ∧
      dot (wedgeNormal θ) (fold x) < g (dot (wedgeDir θ) (fold x)) := by
  have hT : -(F.foot * Real.cos F.θ) = T₂ R := by rw [hF.foot, hF.angle, T₂_eq]; ring
  change (0 < coordS F.θ x ∧ -(F.foot * Real.cos F.θ) < coordT F.θ x ∧
    coordS F.θ x < F.f (coordT F.θ x)) ↔ _
  rw [hT, hF.angle, coordS_eq, coordT_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [hg.eq _ ⟨h2.le, hx⟩] at h3; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [hg.eq _ ⟨h2.le, hx⟩]⟩

/-- A point of `region F` near the vertex, folded up, is in `Ω` or on the open axis segment. -/
theorem region_cases (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) (fold x) < T₁ R) (h : x ∈ region F) :
    (x.im ≠ 0 ∧ fold x ∈ R.Ω) ∨ (x.im = 0 ∧ R.P₂.re < x.re ∧ x.re < 0) := by
  obtain ⟨h1, h2, h3⟩ := (region_iff hθ hF hg hx).1 h
  have hc := cos_pos_of hθ
  have hs := sin_pos_of hθ
  by_cases hi : x.im = 0
  · refine Or.inr ⟨hi, ?_, ?_⟩
    · rw [T₂_eq, dot_dir] at h2
      simp only [fold, hi, abs_zero, zero_mul, add_zero] at h2
      exact lt_of_mul_lt_mul_right h2 hc.le
    · rw [dot_nor] at h1
      simp only [fold, hi, abs_zero, zero_mul, add_zero] at h1
      by_contra hn
      linarith [mul_nonneg (not_lt.1 hn) hs.le]
  · refine Or.inl ⟨hi, (hg.Om _ ⟨h2, hx⟩).2 ⟨max_lt h1 ?_, h3⟩⟩
    have h4 := S_add_T hθ (fold x)
    have : 0 < (fold x).im / Real.cos θ := div_pos (abs_pos.2 hi) hc
    linarith

theorem sym_mem {x : ℂ} (h0 : x.im = 0) (h1 : R.P₂.re < x.re) (h2 : x.re < 0) :
    x ∈ segment ℝ R.P₂ 0 := by
  have h3 := R.P₂_re
  refine ⟨x.re / R.P₂.re, 1 - x.re / R.P₂.re, div_nonneg_of_nonpos h2.le h3.le, ?_, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one_of_neg h3]; exact h1.le
  · apply Complex.ext
    · simp only [smul_zero, add_zero, smul_re, smul_eq_mul]; exact div_mul_cancel₀ _ h3.ne
    · simp [R.P₂_im, h0]

theorem region_closure (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) (fold x) < T₁ R) (h : x ∈ region F) : fold x ∈ closure R.Ω := by
  rcases region_cases hθ hF hg hx h with ⟨-, h1⟩ | ⟨h0, h1, h2⟩
  · exact subset_closure h1
  · rw [fold_of_nonneg h0.ge]; exact R.sym_closure (sym_mem h0 h1 h2)

/-- The part of `region F` with `T < T(P₁)` is open. -/
theorem region_nhds (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g) {x : ℂ}
    (hx : dot (wedgeDir θ) (fold x) < T₁ R) (h : x ∈ region F) :
    ∀ᶠ y in 𝓝 x, y ∈ region F ∧ dot (wedgeDir θ) (fold y) < T₁ R := by
  have hT : Continuous fun y => dot (wedgeDir θ) (fold y) := by
    simp only [dot_dir]
    exact ((continuous_re.comp continuous_fold).mul_const _).add
      ((continuous_im.comp continuous_fold).mul_const _)
  have hS : Continuous fun y => dot (wedgeNormal θ) (fold y) := by
    simp only [dot_nor]
    exact ((continuous_re.comp continuous_fold).mul_const _).neg.add
      ((continuous_im.comp continuous_fold).mul_const _)
  obtain ⟨h1, h2, h3⟩ := (region_iff hθ hF hg hx).1 h
  filter_upwards [hT.continuousAt.eventually_lt_const hx, hS.continuousAt.eventually_const_lt h1,
    hT.continuousAt.eventually_const_lt h2,
    hS.continuousAt.eventually_lt (hg.smooth.continuous.comp hT).continuousAt h3] with y a b c d
  exact ⟨(region_iff hθ hF hg a).2 ⟨b, c, d⟩, a⟩

/-- `V` reflected with the potential. -/
noncomputable def reflV (R : Admissible D θ) (x : ℂ) : ℂ :=
  open Classical in if 0 ≤ x.im then R.V (fold x) else (starRingEnd ℂ) (R.V (fold x))

theorem norm_reflV (x : ℂ) : ‖reflV R x‖ = ‖R.V (fold x)‖ := by
  unfold reflV; split_ifs <;> simp

theorem grad_of_hasFDerivAt {f : ℂ → ℝ} {v x : ℂ} (h : HasFDerivAt f (dotL v) x) :
    grad f x = v := by
  rw [grad, h.fderiv]
  apply Complex.ext <;> simp [dot]

/-- On the closure of `Ω`, the gradient of a `C³` extension of `ϕ` is `V`. -/
theorem extension_grad {k : ℂ → ℝ} {x : ℂ} (hx : x ∈ closure R.Ω) (hk : ContDiffAt ℝ 3 k x)
    (he : ∀ᶠ y in 𝓝[closure R.Ω] x, R.φ y = k y) : fderiv ℝ k x = dotL (R.V x) := by
  have : (𝓝[R.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto (fderiv ℝ k) (𝓝[R.Ω] x) (𝓝 (fderiv ℝ k x)) :=
    (hk.fderiv_right (m := 2) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcd : Continuous dotL := by
    show Continuous fun p : ℂ => p.re • reCLM + p.im • imCLM
    fun_prop
  have h2 : Tendsto (fun y => dotL (R.V y)) (𝓝[R.Ω] x) (𝓝 (dotL (R.V x))) :=
    (hcd.tendsto _).comp ((R.V_cont x hx).mono subset_closure)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  obtain ⟨U, hU, hUx, hUe⟩ := mem_nhdsWithin.1 he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hUx)] with y hy hyU
  have h3 : R.φ =ᶠ[𝓝 y] k := by
    filter_upwards [(R.isOpen.inter hU).mem_nhds ⟨hy, hyU⟩] with z hz
    exact hUe ⟨hz.2, subset_closure hz.1⟩
  rw [← h3.fderiv_eq]; exact ((R.hasDeriv y hy).fderiv).symm

theorem reg_sub_const {f : ℂ → ℝ} {x : ℂ} (h : Reg f x) (c : ℝ) : Reg (fun y => f y - c) x := by
  have : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := by ext1 y; exact fderiv_sub_const c
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.sub contDiffAt_const, by rw [this]; exact h2⟩

/-- **The reflected potential in `region F` near the vertex**: regularity and gradient. -/
theorem potential_facts (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (hF : Unfolds R F) (hg : Shape R F g)
    {x : ℂ} (hx : dot (wedgeDir θ) (fold x) < T₁ R) (h : x ∈ region F) :
    Reg F.φ x ∧ grad F.φ x = reflV R x := by
  have hnear := region_nhds hθ hF hg hx h
  have hloc : F.φ =ᶠ[𝓝 x] fun y => R.φ (fold y) - D.φ₁ 0 := by
    filter_upwards [hnear] with y hy
    exact hF.potential y
  have hns : ∀ y ∈ R.Ω, y ∉ R.Γsonic := fun y hy hs => by
    have h1 : y ∈ frontier R.Ω := by rw [R.frontier_eq]; exact Or.inl (Or.inl (Or.inr hs))
    exact h1.2 (by rwa [R.isOpen.interior_eq])
  rcases region_cases hθ hF hg hx h with ⟨hi, hO⟩ | ⟨h0, h1, h2⟩
  · have hΛ := (R.subset_Lam hO).1
    obtain ⟨k, hk, hke⟩ := smooth_near hθ hg (subset_closure hO) (hns _ hO)
      (fun he => by rw [he, R.P₂_im] at hΛ; exact lt_irrefl _ hΛ)
      (fun he => by rw [he] at hΛ; exact lt_irrefl _ hΛ)
      (fun hs => by
        have h1 : fold x ∈ frontier R.Ω := by rw [R.frontier_eq]; exact Or.inl (Or.inl (Or.inl hs))
        exact h1.2 (by rwa [R.isOpen.interior_eq])) hx
    have hD : HasFDerivAt k (dotL (R.V (fold x))) (fold x) := by
      rw [← extension_grad (subset_closure hO) hk hke]
      exact (hk.differentiableAt (by norm_num)).hasFDerivAt
    have hke' : ∀ᶠ y in 𝓝 (fold x), R.φ y = k y := by
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hke, R.isOpen.mem_nhds hO] with y h5 h6
      exact h5 (subset_closure h6)
    have hpull := (continuous_fold.tendsto x).eventually hke'
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hfe : ∀ᶠ y in 𝓝 x, fold y = cj y := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hlt] with y hy
        apply Complex.ext
        · simp [fold, cj_apply]
        · simp [fold, cj_apply, abs_of_neg (show y.im < 0 from hy)]
      have hfx := hfe.self_of_nhds
      have hloc' : F.φ =ᶠ[𝓝 x] fun y => k (cj y) - D.φ₁ 0 := by
        filter_upwards [hloc, hpull, hfe] with y e1 e2 e3
        rw [e1, e2, e3]
      rw [hfx] at hk hD
      refine ⟨(reg_sub_const (Reg.of_c3 (ContDiffAt.comp x hk cj.contDiff.contDiffAt)) _).congr
        hloc', ?_⟩
      have hd := ((hD.comp x cj.hasFDerivAt).sub_const (D.φ₁ 0)).congr_of_eventuallyEq hloc'
      rw [grad, hd.fderiv, reflV, ite_eq_right (not_le.2 hlt), hfx]
      apply Complex.ext <;> simp [cj_one, cj_I, dot]
    · have hfe : ∀ᶠ y in 𝓝 x, fold y = y := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hgt] with y hy
        exact fold_of_nonneg (le_of_lt hy)
      have hfx := hfe.self_of_nhds
      have hloc' : F.φ =ᶠ[𝓝 x] fun y => k y - D.φ₁ 0 := by
        filter_upwards [hloc, hpull, hfe] with y e1 e2 e3
        rw [e3] at e2
        rw [e1, e3, e2]
      rw [hfx] at hk hD
      refine ⟨(reg_sub_const (Reg.of_c3 hk) _).congr hloc', ?_⟩
      have hd := (hD.sub_const (D.φ₁ 0)).congr_of_eventuallyEq hloc'
      rw [grad_of_hasFDerivAt hd, reflV, ite_eq_left hgt.le, hfx]
  · have hfx := fold_of_nonneg h0.ge
    have hseg := sym_mem (R := R) h0 h1 h2
    have hcl := R.sym_closure hseg
    obtain ⟨k, hk, hke⟩ := smooth_near hθ hg hcl
      (fun hs => Set.disjoint_left.1 R.sonic_sym hs hseg)
      (fun he => by rw [he] at h1; exact lt_irrefl _ h1)
      (fun he => by rw [he] at h2; exact lt_irrefl _ h2)
      (fun hs => (R.shock_Lam hs).1.ne' h0) (hfx ▸ hx)
    obtain ⟨U, hU, hUx, hUe⟩ := mem_nhdsWithin.1 hke
    have hk3 := hk.eventually (by simp)
    -- slip on the axis
    have hslip : ∀ᶠ y in 𝓝 x, y.im = 0 → fderiv ℝ k y I = 0 := by
      filter_upwards [hk3, hU.mem_nhds hUx,
        (isOpen_lt continuous_const continuous_re).mem_nhds h1,
        (isOpen_lt continuous_re continuous_const).mem_nhds h2] with y e1 e2 e3 e4 hy0
      have hys := sym_mem (R := R) hy0 e3 e4
      rw [extension_grad (R.sym_closure hys) e1
        (mem_nhdsWithin.2 ⟨U, hU, e2, hUe⟩), dotL_apply]
      simp [dot, R.V_im_sym hys]
    obtain ⟨hreg, hder⟩ := reg_reflect h0 hk hslip
    have hloc' : F.φ =ᶠ[𝓝 x] fun y => glue k (fun y => k (cj y)) y - D.φ₁ 0 := by
      have hpull := (continuous_fold.tendsto x).eventually
        (by rw [hfx]; exact hU.mem_nhds hUx : ∀ᶠ y in 𝓝 (fold x), y ∈ U)
      filter_upwards [hloc, hpull, hnear] with y e1 e2 e3
      rw [e1, show R.φ (fold y) = k (fold y) from hUe ⟨e2, region_closure hθ hF hg e3.2 e3.1⟩]
      congr 1
      rcases le_total 0 y.im with hy | hy
      · rw [glue_of_nonneg hy, fold_of_nonneg hy]
      · rw [glue_of_nonpos hy fun h => by rw [cj_axis h]]
        congr 1
        apply Complex.ext
        · simp [fold, cj_apply]
        · simp [fold, cj_apply, abs_of_nonpos hy]
    refine ⟨(reg_sub_const hreg _).congr hloc', ?_⟩
    have hd := (hder.sub_const (D.φ₁ 0)).congr_of_eventuallyEq hloc'
    rw [extension_grad hcl hk hke] at hd
    rw [grad_of_hasFDerivAt hd, reflV, ite_eq_left h0.ge, hfx]

theorem T_lt {x : ℂ} {m : ℝ} (h1 : ‖x‖ < m) (h2 : m ≤ T₁ R) : dot (wedgeDir θ) (fold x) < T₁ R := by
  have h3 := (le_abs_self _).trans (abs_dot_dir_le θ (fold x))
  rw [norm_fold] at h3
  linarith

/-- `InteriorRegularity`, from (8.1.3), (15.1.2) and slip on the axis. -/
theorem regularity_input (cited : Cited.Near) (D : Data) : InteriorRegularity (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  refine ⟨m, hm, fun F hF hr x hx hxm => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  exact (potential_facts hθ hR hg (T_lt hxm (Hm _ hr.1 hr.2.1 R)) hx).1

/-- `LipschitzBound`, from Corollary 9.1.3. -/
theorem lipschitz_input (cited : Cited.Near) (D : Data) : LipschitzBound (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  obtain ⟨C, hC, H⟩ := cited.lipschitz D
  refine ⟨m, hm, C, hC.le, fun F hF hr => ?_⟩
  obtain ⟨-, R, hR⟩ := hF
  have hθ := range_mem hσ hr
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hcl : ∀ x ∈ closure (region F), ‖x‖ < m → fold x ∈ closure R.Ω := by
    intro x hx hxm
    rw [mem_closure_iff_nhdsWithin_neBot] at hx
    have hev : ∀ᶠ y in 𝓝[region F] x, fold y ∈ closure R.Ω := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hxm)] with y h1 h2
      exact region_closure hθ hR hg (T_lt h2 (Hm _ hr.1 hr.2.1 R)) h1
    exact isClosed_closure.mem_of_tendsto
      ((continuous_fold.tendsto x).mono_left nhdsWithin_le_nhds) hev
  have hlip : ∀ x ∈ closure R.Ω, ∀ y ∈ closure R.Ω, |R.φ x - R.φ y| ≤ C * dist x y := by
    intro x hx y hy
    have : (𝓝[R.Ω] x ×ˢ 𝓝[R.Ω] y).NeBot := by
      have := mem_closure_iff_nhdsWithin_neBot.1 hx
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      infer_instance
    have l1 := (((R.φ_cont x hx).mono subset_closure).tendsto.comp tendsto_fst).sub
      (((R.φ_cont y hy).mono subset_closure).tendsto.comp
        (tendsto_snd (f := 𝓝[R.Ω] x)))
    have l2 : Tendsto (fun p : ℂ × ℂ => C * dist p.1 p.2) (𝓝[R.Ω] x ×ˢ 𝓝[R.Ω] y)
        (𝓝 (C * dist x y)) := by
      refine ((by fun_prop : Continuous fun p : ℂ × ℂ => C * dist p.1 p.2).tendsto (x, y)).mono_left ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto l1.abs l2 ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact (H _ hθ R p.1 hp.1 p.2 hp.2).2
  intro x hx hxm y hy hym
  rw [hR.potential x, hR.potential y, sub_sub_sub_cancel_right,
    ← dist_eq_norm]
  exact (hlip _ (hcl x hx hxm) _ (hcl y hy hym)).trans
    (mul_le_mul_of_nonneg_left (dist_fold_le x y) hC.le)

end CriticalAngle
