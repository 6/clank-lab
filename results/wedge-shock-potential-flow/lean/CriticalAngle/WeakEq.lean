import CriticalAngle.Points
import WedgeShock.Mirror

/-! # `WeakEquation`, from the weak form in `Λ`

A test function `η` near the vertex is folded: `ζ(ξ) = η(ξ) + η(ξ̄)`. -/

open Set Filter Topology Complex MeasureTheory

namespace CriticalAngle

open WedgeShock hiding dot cj cj_one cj_I
open DetachedShock

variable {D : Data} {θ : ℝ} {R : Admissible D θ} {F : Flow} {g : ℝ → ℝ}

theorem axis_null : volume {x : ℂ | x.im = 0} = 0 := by
  have h : {x : ℂ | x.im = 0} = (LinearMap.ker imLm : Submodule ℝ ℂ) := by ext x; simp
  rw [h]
  refine Measure.addHaar_submodule _ _ fun ht => ?_
  have : I ∈ (LinearMap.ker imLm : Submodule ℝ ℂ) := by rw [ht]; trivial
  simp at this

/-- **Folding an integral.** `S` is the set of integration, `B` a ball outside of which `P` vanishes, and
`E` the upper half of `S ∩ B` up to points where `Q₁`, `Q₂` vanish. -/
theorem fold_integral {S B E : Set ℂ} {P Q₁ Q₂ : ℂ → ℝ} (hB : MeasurableSet B)
    (hS : MeasurableSet (B ∩ S)) (hE : MeasurableSet E) (hEU : ∀ x ∈ E, 0 < x.im)
    (hP : ∀ x, x ∉ B → P x = 0)
    (h1 : ∀ x : ℂ, 0 < x.im → (B ∩ S).indicator P x = E.indicator Q₁ x)
    (h2 : ∀ x : ℂ, 0 < x.im → (B ∩ S).indicator P (WedgeShock.cj x) = E.indicator Q₂ x)
    (i1 : IntegrableOn Q₁ E) (i2 : IntegrableOn Q₂ E) :
    ∫ x in S, P x = ∫ x in E, (Q₁ x + Q₂ x) := by
  have e1 : ∫ x in S, P x = ∫ x in B ∩ S, P x := by
    rw [← Measure.restrict_restrict hB, ← integral_indicator hB]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hP x hx]
  have hcj : MeasurePreserving (WedgeShock.cj : ℂ → ℂ) := measurePreserving_cj
  have j1 := (integrable_indicator_iff hE).2 i1
  have j2 := (integrable_indicator_iff hE).2 i2
  have hem : MeasurableEmbedding (WedgeShock.cj : ℂ → ℂ) :=
    WedgeShock.cj.toHomeomorph.measurableEmbedding
  have j3 : Integrable (fun x => E.indicator Q₂ (WedgeShock.cj x)) :=
    (hcj.integrable_comp_emb hem).2 j2
  have hae : (B ∩ S).indicator P =ᵐ[volume]
      fun x => E.indicator Q₁ x + E.indicator Q₂ (WedgeShock.cj x) := by
    have : ∀ᵐ x : ℂ, x.im ≠ 0 := by
      rw [ae_iff]; simpa using axis_null
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have h3 : x ∉ E := fun h' => absurd (hEU x h') (not_lt.2 h.le)
      have h4 := h2 (WedgeShock.cj x) (by simpa using h)
      rw [cj_cj] at h4
      rw [indicator_of_notMem h3, zero_add, h4]
    · have h3 : WedgeShock.cj x ∉ E := fun h' => by
        have := hEU _ h'
        rw [cj_im] at this; linarith
      rw [indicator_of_notMem h3, add_zero, h1 x h]
  rw [e1, ← integral_indicator hS, integral_congr_ae hae, integral_add j1 j3,
    hcj.integral_comp hem, integral_indicator hE, integral_indicator hE, integral_add i1 i2]

/-- `WeakEquation`, from the weak equation in `Λ`. -/
theorem weak_input (cited : Cited.Near) (D : Data) (hρ : D.ρ₁ = 1) : WeakEquation D.γ D.u₁ (Adm D) D.θd := by
  intro σ hσ
  obtain ⟨m, hm, Hm⟩ := T₁_lower cited D hσ
  have hξ := D.ξ₀_pos
  refine ⟨min m D.ξ₀, by positivity, fun F hF hr η hη hηc hηs => ?_⟩
  obtain ⟨hθ, R, hR⟩ := hF
  obtain ⟨g, hg⟩ := Shape.exists cited hθ hR
  have hmT := Hm _ hr.1 hr.2.1 R
  set B := Metric.ball (0 : ℂ) (min m D.ξ₀) with hBdef
  have hBn : ∀ {x : ℂ}, x ∈ B → ‖x‖ < min m D.ξ₀ := fun h => mem_ball_zero_iff.1 h
  have hBT : ∀ {x : ℂ}, x ∈ B → dot (wedgeDir F.θ) (fold x) < T₁ R := fun h =>
    T_lt ((hBn h).trans_le (min_le_left _ _)) hmT
  have hBcj : ∀ x : ℂ, WedgeShock.cj x ∈ B ↔ x ∈ B := fun x => by
    rw [hBdef, mem_ball_zero_iff, mem_ball_zero_iff, norm_cj]
  -- the test functions
  set η' : ℂ → ℝ := η ∘ WedgeShock.cj with hη'
  have hη's : tsupport η' ⊆ B := fun y hy => by
    have : WedgeShock.cj y ∈ tsupport η := tsupport_comp_subset_preimage η WedgeShock.cj.continuous hy
    exact (hBcj y).1 (hηs this)
  have hη'C : ContDiff ℝ (⊤ : ℕ∞) η' := hη.comp contDiff_cj
  have hη'c : HasCompactSupport η' := hηc.comp_homeomorph WedgeShock.cj.toHomeomorph
  have zero_off : ∀ {k : ℂ → ℝ}, tsupport k ⊆ B → ∀ x ∉ B, k x = 0 ∧ grad k x = 0 := by
    intro k hk x hx
    have h1 : k =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hk h)
    refine ⟨h1.self_of_nhds, ?_⟩
    rw [grad, h1.fderiv_eq]; apply Complex.ext <;> simp
  have dη : ∀ x, DifferentiableAt ℝ η x := fun x => hη.differentiable (by simp) x
  have dη' : ∀ x, DifferentiableAt ℝ η' x := fun x => hη'C.differentiable (by simp) x
  have gradC : ∀ {k : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) k → Continuous (grad k) := by
    intro k hk
    have h1 : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by simp)
    have h2 : grad k = fun x => (fderiv ℝ k x 1 : ℂ) + (fderiv ℝ k x I : ℂ) * I := by
      funext x; apply Complex.ext <;> simp [grad]
    rw [h2]
    exact (continuous_ofReal.comp (h1.clm_apply continuous_const)).add
      ((continuous_ofReal.comp (h1.clm_apply continuous_const)).mul continuous_const)
  have hdot : Continuous fun p : ℂ × ℂ => dot p.1 p.2 := by simp only [dot]; fun_prop
  -- the weak equation for `ζ = η + η'`
  have hζ := cited.weak_solution D hθ R (fun x => η x + η' x) (hη.add hη'C) (hηc.add hη'c) (by
    intro x hx
    have hxB : x ∈ B := by
      rcases tsupport_add η η' hx with h | h
      · exact hηs h
      · exact hη's h
    have h1 := (le_abs_self _).trans (abs_dot_dir_le F.θ x)
    have h2 := hBn hxB
    exact ⟨(h1.trans_lt (h2.trans_le (min_le_left _ _))).trans_le hmT,
      (re_le_norm x).trans_lt (h2.trans_le (min_le_right _ _))⟩)
  have hgradζ : ∀ x, grad (fun x => η x + η' x) x = grad η x + grad η' x := by
    intro x
    have h1 : fderiv ℝ (fun x => η x + η' x) x = fderiv ℝ η x + fderiv ℝ η' x :=
      fderiv_add (dη x) (dη' x)
    rw [grad, h1]; apply Complex.ext <;> simp [grad]
  -- the integrands on the upper half
  let q : (ℂ → ℝ) → ℂ → ℝ := fun k x =>
    D.ρ (normSq (R.V x)) (R.φ x) * (dot (R.V x) (grad k x) - 2 * k x)
  let p : (ℂ → ℝ) → ℂ → ℝ := fun k x => dot ((D.u₁ : ℂ) - x) (grad k x) - 2 * k x
  have cq : ∀ {k : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) k → IntegrableOn (q k) R.Ω := by
    intro k hk
    have hρc : ContinuousOn (fun x => D.ρ (normSq (R.V x)) (R.φ x)) (closure R.Ω) := by
      refine ContinuousOn.rpow_const ?_ fun x _ =>
        Or.inr (by have := D.γ_sub_pos; positivity)
      simp only [Data.cSq]
      exact continuousOn_const.sub (continuousOn_const.mul
        (R.φ_cont.add ((continuous_normSq.comp_continuousOn R.V_cont).div_const 2)))
    have : ContinuousOn (q k) (closure R.Ω) :=
      hρc.mul ((hdot.comp_continuousOn (R.V_cont.prodMk (gradC hk).continuousOn)).sub
        (continuousOn_const.mul hk.continuous.continuousOn))
    exact (this.integrableOn_compact R.isCompact_closure).mono_set subset_closure
  have hLO : MeasurableSet (Lam F.θ) := by
    have h1 : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const continuous_im
    have h2 : IsOpen {x : ℂ | 0 < dot (wedgeNormal F.θ) x} := by
      have h3 : Continuous fun x : ℂ => dot (wedgeNormal F.θ) x := by simp only [dot]; fun_prop
      exact isOpen_lt continuous_const h3
    exact (h1.inter h2).measurableSet
  have cp : ∀ {k : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) k → HasCompactSupport k →
      IntegrableOn (p k) (Lam F.θ \ R.Ω) := by
    intro k hk hkc
    have hc : Continuous (p k) :=
      (hdot.comp ((continuous_const.sub continuous_id).prodMk (gradC hk))).sub
        (continuous_const.mul hk.continuous)
    refine (hc.integrable_of_hasCompactSupport ?_).integrableOn
    refine hkc.mono' fun x hx => ?_
    by_contra hn
    have h1 : k =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    have h2 : grad k x = 0 := by rw [grad, h1.fderiv_eq]; apply Complex.ext <;> simp
    exact hx (by simp only [p, h2, h1.self_of_nhds]; simp [dot])
  -- `region F` and `Ω` in the ball
  have hreg : ∀ x : ℂ, 0 < x.im → x ∈ B → (x ∈ region F ↔ x ∈ R.Ω) := by
    intro x hx hxB
    have hfx := fold_of_nonneg hx.le
    have hT := hBT hxB
    constructor
    · intro h
      rcases region_cases hθ hR hg hT h with ⟨-, h1⟩ | ⟨h0, -⟩
      · rwa [hfx] at h1
      · exact absurd h0 hx.ne'
    · intro h
      rw [region_iff hθ hR hg hT, hfx]
      rw [hfx] at hT
      have h1 := R.subset_Lam h
      have h2 : T₂ R < dot (wedgeDir F.θ) x := hg.right x h
      obtain ⟨h3, h4⟩ := (hg.Om x ⟨h2, hT⟩).1 h
      exact ⟨h1.2, h2, h4⟩
  have hopen : IsOpen (B ∩ region F) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxB, hx⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hxB, region_nhds hθ hR hg (hBT hxB) hx] with y h1 h2
    exact ⟨h1, h2.1⟩
  have houtM : MeasurableSet (B ∩ outer F) := by
    have h1 : B ∩ outer F = (B ∩ {x | 0 < coordS F.θ x}) \ (B ∩ region F) := by
      ext x; simp only [outer, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto
    have h2 : IsOpen {x | 0 < coordS F.θ x} :=
      isOpen_lt continuous_const (by unfold coordS; fun_prop)
    rw [h1]
    exact (Metric.isOpen_ball.inter h2).measurableSet.diff hopen.measurableSet
  have hgη' : ∀ x, grad η' x = WedgeShock.cj (grad η (WedgeShock.cj x)) := grad_cj η
  have hη'0 : ∀ x ∉ B, η (WedgeShock.cj x) = 0 ∧ grad η (WedgeShock.cj x) = 0 := fun x hx =>
    zero_off hηs _ fun h => hx ((hBcj x).1 h)
  -- first integral
  have I1 : (∫ x in region F, pseudoDens D.γ D.u₁ ‖grad F.φ x‖ (F.φ x) *
      (WedgeShock.dot (grad F.φ x) (grad η x) - 2 * η x)) = ∫ x in R.Ω, (q η x + q η' x) := by
    refine fold_integral (B := B) Metric.isOpen_ball.measurableSet hopen.measurableSet
      R.isOpen.measurableSet (fun x hx => (R.subset_Lam hx).1) ?_ ?_ ?_ (cq hη) (cq hη'C)
    · intro x hx
      rw [(zero_off hηs x hx).1, (zero_off hηs x hx).2]; simp [WedgeShock.dot]
    · intro x hx
      by_cases hxB : x ∈ B
      · by_cases hO : x ∈ R.Ω
        · have hrx := (hreg x hx hxB).2 hO
          have hfx := fold_of_nonneg hx.le
          rw [indicator_of_mem (show x ∈ B ∩ region F from ⟨hxB, hrx⟩), indicator_of_mem hO,
            (potential_facts hθ hR hg (hBT hxB) hrx).2, norm_reflV,
            hR.potential x, dens_eq hρ, Complex.sq_norm, reflV,
            ite_eq_left hx.le, hfx]
          rfl
        · rw [indicator_of_notMem fun h => hO ((hreg x hx hxB).1 h.2), indicator_of_notMem hO]
      · rw [indicator_of_notMem fun h => hxB h.1]
        by_cases hO : x ∈ R.Ω
        · rw [indicator_of_mem hO]
          simp only [q]
          rw [(zero_off hηs x hxB).1, (zero_off hηs x hxB).2]; simp [dot]
        · rw [indicator_of_notMem hO]
    · intro x hx
      by_cases hxB : x ∈ B
      · have hcB := (hBcj x).2 hxB
        by_cases hO : x ∈ R.Ω
        · have hrx := (hreg x hx hxB).2 hO
          have hrc := (mem_region_cj F x).2 hrx
          have hfx : fold (WedgeShock.cj x) = x := by
            apply Complex.ext
            · simp [fold]
            · simp [fold, abs_of_pos hx]
          rw [indicator_of_mem (show WedgeShock.cj x ∈ B ∩ region F from ⟨hcB, hrc⟩), indicator_of_mem hO,
            (potential_facts hθ hR hg (hBT hcB) hrc).2, norm_reflV,
            hR.potential, dens_eq hρ, Complex.sq_norm, reflV,
            ite_eq_right (by rw [cj_im]; linarith), hfx]
          simp only [q, hgη']
          congr 2
          simp [WedgeShock.dot, dot]
        · rw [indicator_of_notMem fun h => hO ((hreg x hx hxB).1 ((mem_region_cj F x).1 h.2)),
            indicator_of_notMem hO]
      · rw [indicator_of_notMem fun h => hxB ((hBcj x).1 h.1)]
        by_cases hO : x ∈ R.Ω
        · rw [indicator_of_mem hO]
          simp only [q, hgη']
          rw [(hη'0 x hxB).2, show η' x = 0 from (hη'0 x hxB).1]; simp [dot]
        · rw [indicator_of_notMem hO]
  -- second integral
  have hout : ∀ x : ℂ, 0 < x.im → x ∈ B → (x ∈ outer F ↔ x ∈ Lam F.θ \ R.Ω) := by
    intro x hx hxB
    have : coordS F.θ x = dot (wedgeNormal F.θ) x := by rw [coordS_eq, fold_of_nonneg hx.le]
    simp only [outer, Lam, Set.mem_sdiff, mem_ofPred_eq, this, hreg x hx hxB, hx, true_and]
  have houtcj : ∀ x : ℂ, WedgeShock.cj x ∈ outer F ↔ x ∈ outer F := fun x =>
    Set.ext_iff.1 (preimage_outer F) x
  have I2 : (∫ x in outer F, (WedgeShock.dot ((D.u₁ : ℂ) - x) (grad η x) - 2 * η x))
      = ∫ x in Lam F.θ \ R.Ω, (p η x + p η' x) := by
    refine fold_integral (B := B) Metric.isOpen_ball.measurableSet houtM
      (hLO.diff R.isOpen.measurableSet) (fun x hx => hx.1.1) ?_ ?_ ?_ (cp hη hηc) (cp hη'C hη'c)
    · intro x hx
      rw [(zero_off hηs x hx).1, (zero_off hηs x hx).2]; simp [WedgeShock.dot]
    · intro x hx
      by_cases hxB : x ∈ B
      · by_cases hO : x ∈ Lam F.θ \ R.Ω
        · rw [indicator_of_mem (show x ∈ B ∩ outer F from ⟨hxB, (hout x hx hxB).2 hO⟩), indicator_of_mem hO]; rfl
        · rw [indicator_of_notMem fun h => hO ((hout x hx hxB).1 h.2), indicator_of_notMem hO]
      · rw [indicator_of_notMem fun h => hxB h.1]
        by_cases hO : x ∈ Lam F.θ \ R.Ω
        · rw [indicator_of_mem hO]
          simp only [p]
          rw [(zero_off hηs x hxB).1, (zero_off hηs x hxB).2]; simp [dot]
        · rw [indicator_of_notMem hO]
    · intro x hx
      by_cases hxB : x ∈ B
      · by_cases hO : x ∈ Lam F.θ \ R.Ω
        · rw [indicator_of_mem (show WedgeShock.cj x ∈ B ∩ outer F from
            ⟨(hBcj x).2 hxB, (houtcj x).2 ((hout x hx hxB).2 hO)⟩),
            indicator_of_mem hO]
          simp only [p, hgη']
          congr 1
          simp [WedgeShock.dot, dot]
        · rw [indicator_of_notMem fun h => hO ((hout x hx hxB).1 ((houtcj x).1 h.2)),
            indicator_of_notMem hO]
      · rw [indicator_of_notMem fun h => hxB ((hBcj x).1 h.1)]
        by_cases hO : x ∈ Lam F.θ \ R.Ω
        · rw [indicator_of_mem hO]
          simp only [p, hgη']
          rw [(hη'0 x hxB).2, show η' x = 0 from (hη'0 x hxB).1]; simp [dot]
        · rw [indicator_of_notMem hO]
  rw [I1, I2, ← hζ]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [q, hgradζ, dot, add_re, add_im]; ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [p, hgradζ, hρ, dot, add_re, add_im]; ring

end CriticalAngle
