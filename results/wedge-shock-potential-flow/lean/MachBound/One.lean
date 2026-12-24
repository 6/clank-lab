import WedgeShock.Geometry
import WedgeShock.Mirror
import MachBound.Shock

/-! # One flow: the maximum of `M² + ε (1 - |x|²/R²)` over the closed upper half region -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

/-- The flow region before reflection: the part above the symmetry axis. -/
def upperR (F : Flow) : Set ℂ := region F ∩ {x | 0 < x.im}

/-- What is used of one flow near the vertex. `cl`, `Cm` bound `c²`. All limits at boundary points
are taken from the upper half region. -/
structure Local (γ u δ cl Cm : ℝ) (F : Flow) : Prop where
  angle_pos : 0 < F.θ
  angle_lt : F.θ < Real.pi / 2
  foot_pos : 0 < F.foot
  graph : GraphAt δ F
  foot_val : F.f (-(F.foot * Real.cos F.θ)) = F.foot * Real.sin F.θ
  contf : ContinuousOn F.f (Ico (-(F.foot * Real.cos F.θ)) δ)
  contφ : ∀ x ∈ closure (upperR F), ‖x‖ < δ → ContinuousWithinAt F.φ (closure (upperR F)) x
  eqn : ∀ x ∈ upperR F, ‖x‖ < δ → WedgeShock.eqn γ u F.φ x = 0
  dens : ∀ x ∈ upperR F, ‖x‖ < δ → cl ≤ cs γ u F.φ x ∧ cs γ u F.φ x ≤ Cm
  mach : ∀ x ∈ upperR F, ‖x‖ < δ → ‖grad F.φ x‖ ^ 2 ≤ cs γ u F.φ x
  order : ∀ x ∈ upperR F, ‖x‖ < δ → F.φ x ≤ phi1 u x
  smooth : ∀ x ∈ closure (upperR F), ‖x‖ < δ → x ≠ 0 → x ≠ footPt F → x ∉ shockSet F →
    ∃ g, ContDiffAt ℝ 3 g x ∧ ∀ᶠ y in 𝓝[upperR F] x, g y = F.φ y
  smooth_shock : ∀ x ∈ shockSet F, 0 < x.im → ‖x‖ < δ →
    DifferentiableAt ℝ F.f (coordT F.θ x) ∧
    ∃ g, ContDiffAt ℝ 2 g x ∧ ∀ᶠ y in 𝓝[upperR F] x, g y = F.φ y
  slip_wedge : ∀ x : ℂ, 0 < x.im → coordS F.θ x = 0 → ‖x‖ < δ → ∀ p,
    Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p) → dot p (nuV F.θ) = 0
  slip_axis : ∀ t : ℝ, -F.foot < t → t < 0 → ‖(t : ℂ)‖ < δ → ∀ p,
    Tendsto (grad F.φ) (𝓝[upperR F] (t : ℂ)) (𝓝 p) → p.im = 0
  trace : ∀ x ∈ shockSet F, 0 < x.im → ‖x‖ < δ → F.φ x = phi1 u x
  flux : ∀ x ∈ shockSet F, 0 < x.im → ‖x‖ < δ → ∀ p,
    Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p) →
      pseudoDens γ u ‖p‖ (F.φ x) *
          (dot p (nuV F.θ) - deriv F.f (coordT F.θ x) * dot p (tauV F.θ)) =
        dot (up u x) (nuV F.θ) - deriv F.f (coordT F.θ x) * dot (up u x) (tauV F.θ)
  vertex : Tendsto (grad F.φ) (𝓝[upperR F] 0) (𝓝 0)
  normal : F.φ (footPt F) = phi1 u (footPt F) ∧
    ∃ p : ℂ, Tendsto (grad F.φ) (𝓝[upperR F] (footPt F)) (𝓝 p) ∧ p.im = 0 ∧
      pseudoDens γ u ‖p‖ (F.φ (footPt F)) * p.re = u + F.foot

variable {γ u δ cl Cm : ℝ} {F : Flow}

theorem mem_upperR {x : ℂ} : x ∈ upperR F ↔ 0 < x.im ∧ 0 < dot x (nuV F.θ) ∧
    -(F.foot * Real.cos F.θ) < dot x (tauV F.θ) ∧ dot x (nuV F.θ) < F.f (dot x (tauV F.θ)) := by
  constructor
  · rintro ⟨h, hi⟩
    have hi' : 0 < x.im := hi
    rw [region, mem_ofPred_eq, coordT_eq hi'.le, coordS_eq hi'.le] at h
    exact ⟨hi', h⟩
  · rintro ⟨hi, h⟩
    refine ⟨?_, hi⟩
    rw [region, mem_ofPred_eq, coordT_eq hi.le, coordS_eq hi.le]
    exact h

theorem continuous_dot_left (w : ℂ) : Continuous fun x : ℂ => dot x w := by unfold dot; fun_prop

/-- Near a point of the ball the upper region is open. -/
theorem Local.isOpen (h : Local γ u δ cl Cm F) : IsOpen (upperR F ∩ Metric.ball 0 δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hb⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_upperR.1 hx
  have hT : dot x (tauV F.θ) < δ :=
    (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt (mem_ball_zero_iff.1 hb))
  have cT := (continuous_dot_left (tauV F.θ)).continuousAt (x := x)
  have cS := (continuous_dot_left (nuV F.θ)).continuousAt (x := x)
  have cf : ContinuousAt F.f (dot x (tauV F.θ)) :=
    h.contf.continuousAt (Ico_mem_nhds h3 hT)
  have cf' : ContinuousAt (fun y => F.f (dot y (tauV F.θ))) x := 
    ContinuousAt.comp (f := fun y => dot y (tauV F.θ)) (g := F.f) cf cT
  refine inter_mem ?_ (Metric.isOpen_ball.mem_nhds hb)
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h1),
    cS.eventually (lt_mem_nhds h2), cT.eventually (lt_mem_nhds h3),
    (cf'.sub cS).eventually (lt_mem_nhds (sub_pos.2 h4))] with y a b c d
  exact mem_upperR.2 ⟨a, b, c, sub_pos.1 d⟩

theorem nhdsWithin_ball {S : Set ℂ} {x : ℂ} (hx : ‖x‖ < δ) :
    𝓝[S ∩ Metric.ball 0 δ] x = 𝓝[S] x := by
  rw [inter_comm]
  exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)))

/-- Points of the boundary are reached along segments from inside. -/
theorem mem_closure_of_line {S : Set ℂ} {x v : ℂ} (h : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s * v ∈ S) :
    x ∈ closure S := by
  have hc : Tendsto (fun s : ℝ => x + s * v) (𝓝[>] 0) (𝓝 x) := by
    have := (hasDerivAt_line x v 0).continuousAt.tendsto
    rw [line_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hc h

/-- A local extension has the limits of the gradient as its gradient. -/
theorem ext_grad {U : Set ℂ} {g φ : ℂ → ℝ} {x : ℂ} (hU : ∀ᶠ y in 𝓝 x, y ∈ U → U ∈ 𝓝 y)
    (hg : ContDiffAt ℝ 2 g x) (he : ∀ᶠ y in 𝓝[U] x, g y = φ y) :
    ∀ᶠ y in 𝓝 x, Tendsto (grad φ) (𝓝[U] y) (𝓝 (grad g y)) := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (grad g) y := by
    filter_upwards [hg.eventually (by simp)] with y hy
    have := (hy.fderiv_right (m := 1) (by norm_num)).continuousAt
    have : ContinuousAt (fun z => cj (toC (fderiv ℝ g z))) y :=
      cj.continuous.continuousAt.comp (toC.continuous.continuousAt.comp this)
    convert this using 2 with z
    apply Complex.ext <;> simp [toC, grad]
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [hc, (he.and hU).eventually_nhds] with y hy hy2
  refine (hy.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hy2.eventually_nhds] with z hz hzU
  have h3 : g =ᶠ[𝓝 z] φ := by
    filter_upwards [hz, hz.self_of_nhds.2 hzU] with w hw hwU
    exact hw.1 hwU
  simp only [grad, h3.fderiv_eq]

theorem Local.nhds_open (h : Local γ u δ cl Cm F) {x : ℂ} (hx : ‖x‖ < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ upperR F → upperR F ∈ 𝓝 y := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy hyU
  exact mem_of_superset (h.isOpen.mem_nhds ⟨hyU, hy⟩) inter_subset_left

/-- The position of a point of the closed upper region. -/
theorem Local.cases (h : Local γ u δ cl Cm F) {x : ℂ} (hx : x ∈ closure (upperR F))
    (hxδ : ‖x‖ < δ) : x = 0 ∨ x = footPt F ∨ (∃ t : ℝ, x = t ∧ -F.foot < t ∧ t < 0) ∨
      (0 < x.im ∧ dot x (nuV F.θ) = 0) ∨ x ∈ upperR F ∨ (0 < x.im ∧ x ∈ shockSet F) := by
  have hc : 0 < Real.cos F.θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos, Real.pi_pos], h.angle_lt⟩
  have hs : 0 < Real.sin F.θ :=
    Real.sin_pos_of_pos_of_lt_pi h.angle_pos (by linarith [Real.pi_pos, h.angle_lt])
  have hsub : ∀ {P : ℂ → Prop}, IsClosed {y | P y} → (∀ y ∈ upperR F, P y) → P x :=
    fun hP hy => closure_minimal (fun y hyU => hy y hyU) hP hx
  have h1 : 0 ≤ x.im := hsub (P := fun y => 0 ≤ y.im) (isClosed_le continuous_const continuous_im)
    fun y hy => (mem_upperR.1 hy).1.le
  have h2 : 0 ≤ dot x (nuV F.θ) := hsub (P := fun y => 0 ≤ dot y (nuV F.θ))
    (isClosed_le continuous_const (continuous_dot_left _)) fun y hy => (mem_upperR.1 hy).2.1.le
  have h3 : -(F.foot * Real.cos F.θ) ≤ dot x (tauV F.θ) :=
    hsub (P := fun y => -(F.foot * Real.cos F.θ) ≤ dot y (tauV F.θ))
    (isClosed_le continuous_const (continuous_dot_left _)) fun y hy => (mem_upperR.1 hy).2.2.1.le
  have hT : dot x (tauV F.θ) < δ := (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt hxδ)
  have h4 : dot x (nuV F.θ) ≤ F.f (dot x (tauV F.θ)) := by
    have : (𝓝[upperR F] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have cT : Tendsto (fun y => dot y (tauV F.θ)) (𝓝[upperR F] x)
        (𝓝[Ico (-(F.foot * Real.cos F.θ)) δ] (dot x (tauV F.θ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_dot_left _).tendsto x).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((continuous_dot_left (tauV F.θ)).tendsto x).eventually (gt_mem_nhds hT))] with y a b
      exact ⟨(mem_upperR.1 a).2.2.1.le, b⟩
    refine le_of_tendsto_of_tendsto
      (((continuous_dot_left (nuV F.θ)).tendsto x).mono_left nhdsWithin_le_nhds)
      ((h.contf _ ⟨h3, hT⟩).tendsto.comp cT) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (mem_upperR.1 hy).2.2.2.le
  have him := im_eq F.θ x
  rcases h1.eq_or_lt with h0 | h0
  · -- on the axis
    have hr : x = (x.re : ℂ) := by apply Complex.ext <;> simp [h0.symm]
    have e1 : dot x (nuV F.θ) = -(x.re * Real.sin F.θ) := by simp [dot, nuV, h0.symm]
    have e2 : dot x (tauV F.θ) = x.re * Real.cos F.θ := by simp [dot, tauV, h0.symm]
    have k1 : x.re ≤ 0 := by
      by_contra hcon; have := mul_pos (not_le.1 hcon) hs; linarith
    have k2 : -F.foot ≤ x.re := by
      by_contra hcon; have := mul_lt_mul_of_pos_right (not_le.1 hcon) hc; linarith
    rcases k1.eq_or_lt with k | k
    · left; rw [hr, k]; simp
    rcases k2.eq_or_lt with k' | k'
    · right; left; rw [hr, ← k']; rfl
    · exact Or.inr (Or.inr (Or.inl ⟨x.re, hr, k', k⟩))
  · rcases h2.eq_or_lt with h5 | h5
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h5.symm⟩)))
    · -- strict in `T`
      have h6 : -(F.foot * Real.cos F.θ) < dot x (tauV F.θ) ∨ x = footPt F := by
        rcases h3.eq_or_lt with h7 | h7
        · right
          rw [← h7, h.foot_val] at h4
          rw [← h7] at him
          have := mul_le_mul_of_nonneg_right h4 hc.le
          linarith
        · exact Or.inl h7
      rcases h6 with h6 | h6
      · rcases h4.eq_or_lt with h8 | h8
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, ?_⟩))))
          rw [shockSet, mem_ofPred_eq, coordT_eq h0.le, coordS_eq h0.le]; exact ⟨h6, h8⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_upperR.2 ⟨h0, h5, h6, h8⟩)))))
      · exact Or.inr (Or.inl h6)

/-- Entering the upper region from a boundary point in a direction `v`. -/
theorem Local.enter (h : Local γ u δ cl Cm F) {x v : ℂ} (hxδ : ‖x‖ < δ)
    (h1 : 0 < x.im ∨ (x.im = 0 ∧ 0 < v.im))
    (h2 : 0 < dot x (nuV F.θ) ∨ (dot x (nuV F.θ) = 0 ∧ 0 < dot v (nuV F.θ)))
    (h3 : -(F.foot * Real.cos F.θ) < dot x (tauV F.θ))
    (h4 : dot x (nuV F.θ) < F.f (dot x (tauV F.θ)) ∨ (dot x (nuV F.θ) = F.f (dot x (tauV F.θ)) ∧
      dot v (tauV F.θ) = 0 ∧ dot v (nuV F.θ) < 0)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, x + s * v ∈ upperR F := by
  have hT : dot x (tauV F.θ) < δ := (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt hxδ)
  have lin : ∀ A B : ℝ, (0 < A ∨ (A = 0 ∧ 0 < B)) → ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < A + s * B := by
    rintro A B (hA | ⟨rfl, hB⟩)
    · have : ContinuousAt (fun s : ℝ => A + s * B) 0 := by fun_prop
      exact (this.eventually (lt_mem_nhds (by simpa using hA))).filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [zero_add]; exact mul_pos hs hB
  have cT : ContinuousAt (fun s : ℝ => dot x (tauV F.θ) + s * dot v (tauV F.θ)) 0 := by fun_prop
  have k3 : ∀ᶠ s : ℝ in 𝓝[>] 0, -(F.foot * Real.cos F.θ) < dot x (tauV F.θ) +
      s * dot v (tauV F.θ) :=
    (cT.eventually (lt_mem_nhds (by simpa using h3))).filter_mono nhdsWithin_le_nhds
  have k4 : ∀ᶠ s : ℝ in 𝓝[>] 0, dot x (nuV F.θ) + s * dot v (nuV F.θ) <
      F.f (dot x (tauV F.θ) + s * dot v (tauV F.θ)) := by
    rcases h4 with h4 | ⟨h4, h5, h6⟩
    · have cf : ContinuousAt F.f (dot x (tauV F.θ) + 0 * dot v (tauV F.θ)) := by
        rw [zero_mul, add_zero]; exact h.contf.continuousAt (Ico_mem_nhds h3 hT)
      have cf' : ContinuousAt (fun s : ℝ => F.f (dot x (tauV F.θ) + s * dot v (tauV F.θ))) 0 :=
        ContinuousAt.comp (f := fun s : ℝ => dot x (tauV F.θ) + s * dot v (tauV F.θ)) (g := F.f)
          cf cT
      have cS : ContinuousAt (fun s : ℝ => dot x (nuV F.θ) + s * dot v (nuV F.θ)) 0 := by fun_prop
      have := (cf'.sub cS).eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa using h4))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs => sub_pos.1 hs
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h5, mul_zero, add_zero, h4]
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < s from hs) h6
      linarith
  filter_upwards [lin _ _ h1, lin _ _ h2, k3, k4] with s a b c d
  rw [mem_upperR]
  simp only [dot_add_mul, add_im, im_ofReal_mul]
  exact ⟨a, b, c, d⟩

theorem eqn_congr {g φ : ℂ → ℝ} {y : ℂ} (h : g =ᶠ[𝓝 y] φ) :
    WedgeShock.eqn γ u g y = WedgeShock.eqn γ u φ y := by
  simp only [WedgeShock.eqn, hess, grad, h.fderiv_eq, h.fderiv.fderiv_eq, h.eq_of_nhds]

/-- What a local extension inherits. -/
theorem Local.ext_data (h : Local γ u δ cl Cm F) {x : ℂ} (hxδ : ‖x‖ < δ) {g : ℂ → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (he : ∀ᶠ y in 𝓝[upperR F] x, g y = F.φ y) :
    (∀ᶠ y in 𝓝 x, y ∈ closure (upperR F) → g y = F.φ y ∧
      Tendsto (grad F.φ) (𝓝[upperR F] y) (𝓝 (grad g y))) ∧
    ∀ᶠ y in 𝓝[upperR F] x, WedgeShock.eqn γ u g y = 0 := by
  have hb : ∀ᶠ y in 𝓝 x, ‖y‖ < δ := continuous_norm.continuousAt.eventually (gt_mem_nhds hxδ)
  have he' := eventually_nhdsWithin_iff.1 he
  constructor
  · filter_upwards [ext_grad (h.nhds_open hxδ) hg he, he'.eventually_nhds, hb,
      hg.eventually (by simp)] with y y1 y2 y3 y4 hy
    refine ⟨?_, y1⟩
    have : (𝓝[upperR F] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    refine tendsto_nhds_unique (y4.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((h.contφ y hy y3).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' ?_)
    exact (eventually_nhdsWithin_iff.2 y2).mono fun z hz => hz.symm
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [he'.eventually_nhds, h.nhds_open hxδ, hb] with y y1 y2 y3 hy
    rw [eqn_congr (φ := F.φ), h.eqn y hy y3]
    filter_upwards [y1, y2 hy] with z a b
    exact a b

/-- Inequalities at a boundary point, for the limit `p` of the gradient. -/
theorem Local.limit_props (h : Local γ u δ cl Cm F) {x p : ℂ} (hx : x ∈ closure (upperR F))
    (hxδ : ‖x‖ < δ) (hp : Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p)) :
    cl ≤ pseudoSoundSq γ u ‖p‖ (F.φ x) ∧ pseudoSoundSq γ u ‖p‖ (F.φ x) ≤ Cm ∧
      ‖p‖ ^ 2 ≤ pseudoSoundSq γ u ‖p‖ (F.φ x) ∧ F.φ x ≤ phi1 u x := by
  have : (𝓝[upperR F] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hφ : Tendsto F.φ (𝓝[upperR F] x) (𝓝 (F.φ x)) :=
    (h.contφ x hx hxδ).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have hc : Tendsto (cs γ u F.φ) (𝓝[upperR F] x) (𝓝 (pseudoSoundSq γ u ‖p‖ (F.φ x))) := by
    unfold cs pseudoSoundSq soundSq
    exact ((((hp.norm.pow 2).const_sub (u ^ 2)).const_mul ((γ - 1) / 2)).const_add 1).sub
      (hφ.const_mul (γ - 1))
  have hb : ∀ᶠ y in 𝓝[upperR F] x, y ∈ upperR F ∧ ‖y‖ < δ :=
    Filter.Eventually.and self_mem_nhdsWithin ((continuous_norm.continuousAt.eventually
      (gt_mem_nhds hxδ)).filter_mono nhdsWithin_le_nhds)
  have h1 : Continuous (phi1 u) := by unfold phi1; fun_prop
  exact ⟨ge_of_tendsto hc (hb.mono fun y hy => (h.dens y hy.1 hy.2).1),
    le_of_tendsto hc (hb.mono fun y hy => (h.dens y hy.1 hy.2).2),
    le_of_tendsto_of_tendsto (hp.norm.pow 2) hc (hb.mono fun y hy => h.mach y hy.1 hy.2),
    le_of_tendsto_of_tendsto hφ ((h1.tendsto x).mono_left nhdsWithin_le_nhds)
      (hb.mono fun y hy => h.order y hy.1 hy.2)⟩

/-- Off the shock: the graph is strictly above the axis and the wedge. -/
theorem Local.axis_facts (h : Local γ u δ cl Cm F) {t : ℝ} (h1 : -F.foot < t) (h2 : t < 0)
    (hδ : ‖(t : ℂ)‖ < δ) : (t : ℂ) ∉ shockSet F ∧ (t : ℂ) ∈ closure (upperR F) := by
  have hc : 0 < Real.cos F.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos, Real.pi_pos], h.angle_lt⟩
  have hs : 0 < Real.sin F.θ :=
    Real.sin_pos_of_pos_of_lt_pi h.angle_pos (by linarith [Real.pi_pos, h.angle_lt])
  have hm := axisSeg_subset_region h.graph h.angle_pos h.angle_lt
    ((norm_nonneg _).trans_lt hδ) ⟨t, ⟨h1, h2⟩, rfl⟩
  refine ⟨fun hsh => absurd hsh.2 (ne_of_lt hm.2.2), mem_closure_of_line (v := I) ?_⟩
  have hm' := hm
  rw [region, mem_ofPred_eq, coordT_eq (by simp), coordS_eq (by simp)] at hm'
  exact h.enter hδ (Or.inr (by simp)) (Or.inl hm'.1) hm'.2.1 (Or.inl hm'.2.2)

theorem Local.wedge_facts (h : Local γ u δ cl Cm F) {x : ℂ} (h1 : 0 < x.im)
    (h2 : dot x (nuV F.θ) = 0) (hδ : ‖x‖ < δ) : x ∉ shockSet F ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, x + s * nuV F.θ ∈ upperR F := by
  have hs : 0 < Real.sin F.θ :=
    Real.sin_pos_of_pos_of_lt_pi h.angle_pos (by linarith [Real.pi_pos, h.angle_lt])
  have hc : 0 < Real.cos F.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos, Real.pi_pos], h.angle_lt⟩
  have hT : 0 < dot x (tauV F.θ) := by
    have := im_eq F.θ x
    rw [h2, zero_mul, add_zero] at this
    rw [this] at h1; exact pos_of_mul_pos_left h1 hs.le
  have hT2 : dot x (tauV F.θ) < δ := (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt hδ)
  have hT3 : -(F.foot * Real.cos F.θ) < dot x (tauV F.θ) := by
    have := mul_pos h.foot_pos hc; linarith
  have hf := (le_max_left _ _).trans_lt (h.graph _ hT3 hT2)
  constructor
  · intro hsh
    have := hsh.2
    rw [coordT_eq h1.le, coordS_eq h1.le, h2] at this
    linarith
  · exact h.enter hδ (Or.inl h1) (Or.inr ⟨h2, by
      rw [(isFrame_upper F.θ).facts.2.1]; norm_num⟩) hT3 (Or.inl (by rwa [h2]))

end MachBound
