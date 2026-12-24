import MachBound.Max
import WedgeShock.BlowUp

/-! # `UniformEllipticity` as a theorem

The new hypotheses are conditions on *each* admissible solution, quoted from [B]
Definition 15.1.2 (which repeats Definition 8.1.1 for subsonic reflections) and Problem 2.6.1, and
one uniform bound, on the density. `CriticalAngle/Mach.lean` proves them all from `Admissible` and the
Lipschitz bound. `δ` is uniform in them only because `region F` describes the
flow domain near the vertex, below the shock graph and away from `Γ_sonic` and `P₀`.
All limits at boundary points are from `upperR F`, the flow region above the symmetry axis. -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

/-- **Cited, [B] Lemma 9.1.4 with Proposition 15.2.2**: "There exists C > 0 such that, for any
admissible solution ϕ of Problem 2.6.1, (2/(γ+1))^{1/(γ-1)} ρ₁ ≤ ρ ≤ C in Ω". Here for
`c² = ρ^(γ-1)`. This is the only new hypothesis that is uniform in the solution. -/
def DensityBounds (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∃ m > 0, ∃ C : ℝ, ∀ F, Adm F → InRange θd σ F → ∀ x ∈ region F, ‖x‖ < δ →
    m ≤ pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x) ∧ pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x) ≤ C

/-- **Cited, [B] (15.1.4)**, in a weaker form: "Equation (2.2.8) is strictly elliptic in
Ω̄ \\ Γ̄_sonic: |Dϕ| < c(|Dϕ|², ϕ)". No margin is assumed, only `|Dφ| ≤ c`, and only inside. -/
def EllipticEach (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F → ∀ x ∈ region F, ‖x‖ < δ →
    ‖grad F.φ x‖ ^ 2 ≤ pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x)

/-- **Cited, [B] (15.1.5)**: "In Ω, ϕ₂ ≤ ϕ ≤ ϕ₁"; the second inequality. It gives the
direction of the flow through the shock ([B] Lemma 8.1.7). -/
def BelowIncident (u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F → ∀ x ∈ region F, ‖x‖ < δ →
    F.φ x ≤ u * x.re - ‖x‖ ^ 2 / 2

/-- **Cited, [B] (15.1.2) and Definition 15.1.2 (i)**: "ϕ ∈ C³(Ω̄ \\ {P₀, P₂, P₃}) ∩ C¹(Ω̄)"
((8.1.3): "C³(Ω̄ \\ (Γ̄_sonic ∪ {P₂, P₃}))") and "Γ_shock is C² in its relative interior".
Stated as local extensions, which `CriticalAngle/Regular.lean` proves from one-sided limits of the derivatives: `C³` at interior points and on the open axis and wedge sides, only `C²`
at the open shock, where the graph function need only be differentiable. -/
def ClosedRegularity (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F →
    (∀ x ∈ closure (upperR F), ‖x‖ < δ → x ≠ 0 → x ≠ footPt F → x ∉ shockSet F →
      ∃ g, ContDiffAt ℝ 3 g x ∧ ∀ᶠ y in 𝓝[upperR F] x, g y = F.φ y) ∧
    ∀ x ∈ shockSet F, 0 < x.im → ‖x‖ < δ → DifferentiableAt ℝ F.f (coordT F.θ x) ∧
      ∃ g, ContDiffAt ℝ 2 g x ∧ ∀ᶠ y in 𝓝[upperR F] x, g y = F.φ y

/-- **Cited, [B] Problem 2.6.1 (iv)**: "Dϕ · ν = 0 on Γ_wedge ∪ Γ_sym". `p` is the value of `Dφ`
at the boundary point, as a limit from inside. -/
def SlipOnWalls (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F →
    (∀ x : ℂ, 0 < x.im → coordS F.θ x = 0 → ‖x‖ < δ → ∀ p,
      Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p) → dot p (nuV F.θ) = 0) ∧
    ∀ t : ℝ, -F.foot < t → t < 0 → ‖(t : ℂ)‖ < δ → ∀ p,
      Tendsto (grad F.φ) (𝓝[upperR F] (t : ℂ)) (𝓝 p) → p.im = 0

/-- **Cited, [B] Problem 2.6.1 (ii)**: "ϕ = ϕ₁ and ρDϕ · ν = ρ₁Dϕ₁ · ν on the free boundary
Γ_shock", the second equation, with the normal `ν_w - f'(T) τ_w`; `Dφ₁ = (u,0) - x`. -/
def MassFluxOnShock (γ u : ℝ) (Adm : Flow → Prop) (θd : ℝ) : Prop :=
  ∀ σ > 0, ∃ δ > 0, ∀ F, Adm F → InRange θd σ F → ∀ x ∈ shockSet F, 0 < x.im → ‖x‖ < δ → ∀ p,
    Tendsto (grad F.φ) (𝓝[upperR F] x) (𝓝 p) →
      pseudoDens γ u ‖p‖ (F.φ x) *
          (dot p (nuV F.θ) - deriv F.f (coordT F.θ x) * dot p (tauV F.θ)) =
        dot ((u : ℂ) - x) (nuV F.θ) - deriv F.f (coordT F.θ x) * dot ((u : ℂ) - x) (tauV F.θ)

/-- **By construction, [B] Remark 8.1.3**: "Let ϕ^ext be the even extension of ϕ into Ω^ext". -/
def EvenInAxis (Adm : Flow → Prop) : Prop :=
  ∀ F, Adm F → ∀ x ∈ region F, F.φ (cj x) = F.φ x

variable {γ u θd : ℝ}

theorem common_delta {ι : Type*} (s : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i) :
    ∃ δ > 0, ∀ i ∈ s, δ ≤ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, h0, h1⟩ := ih fun i hi => hd i (Finset.mem_insert_of_mem hi)
    refine ⟨min δ (d a), lt_min h0 (hd a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 i hi)

/-- The inputs give the one-flow data, with common constants. -/
theorem exists_local (hγ : 1 < γ) (h0 : 0 ≤ θd) (Adm : Flow → Prop)
    (graph : GraphStructure Adm θd) (lipschitz : LipschitzBound Adm θd)
    (regularity : InteriorRegularity Adm θd) (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot γ u Adm) (weak : WeakEquation γ u Adm θd)
    (trace : ShockTrace u Adm θd) (density : DensityBounds γ u Adm θd)
    (elliptic : EllipticEach γ u Adm θd) (below : BelowIncident u Adm θd)
    (closed : ClosedRegularity Adm θd) (slip : SlipOnWalls Adm θd)
    (flux : MassFluxOnShock γ u Adm θd) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ > 0, ∃ cl > 0, ∃ Cm ≥ 1, ∀ F, Adm F → InRange θd σ F → Local γ u δ cl Cm F := by
  obtain ⟨d₁, h₁, K, H₁⟩ := graph σ hσ
  obtain ⟨d₂, h₂, L, hL, H₂⟩ := lipschitz σ hσ
  obtain ⟨d₃, h₃, H₃⟩ := regularity σ hσ
  obtain ⟨d₄, h₄, H₄⟩ := weak σ hσ
  obtain ⟨d₅, h₅, H₅⟩ := trace σ hσ
  obtain ⟨d₆, h₆, m, hm, C, H₆⟩ := density σ hσ
  obtain ⟨d₇, h₇, H₇⟩ := elliptic σ hσ
  obtain ⟨d₈, h₈, H₈⟩ := below σ hσ
  obtain ⟨d₉, h₉, H₉⟩ := closed σ hσ
  obtain ⟨d₁₀, h₁₀, H₁₀⟩ := slip σ hσ
  obtain ⟨d₁₁, h₁₁, H₁₁⟩ := flux σ hσ
  obtain ⟨δ, hδ, hle⟩ := common_delta Finset.univ
    ![d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁] (by
      intro i _; fin_cases i <;> assumption)
  have e₁ : δ ≤ d₁ := hle 0 (Finset.mem_univ _)
  have e₂ : δ ≤ d₂ := hle 1 (Finset.mem_univ _)
  have e₃ : δ ≤ d₃ := hle 2 (Finset.mem_univ _)
  have e₄ : δ ≤ d₄ := hle 3 (Finset.mem_univ _)
  have e₅ : δ ≤ d₅ := hle 4 (Finset.mem_univ _)
  have e₆ : δ ≤ d₆ := hle 5 (Finset.mem_univ _)
  have e₇ : δ ≤ d₇ := hle 6 (Finset.mem_univ _)
  have e₈ : δ ≤ d₈ := hle 7 (Finset.mem_univ _)
  have e₉ : δ ≤ d₉ := hle 8 (Finset.mem_univ _)
  have e₁₀ : δ ≤ d₁₀ := hle 9 (Finset.mem_univ _)
  have e₁₁ : δ ≤ d₁₁ := hle 10 (Finset.mem_univ _)
  refine ⟨δ, hδ, m, hm, max C 1, le_max_right _ _, fun F ha hr => ?_⟩
  obtain ⟨g1, g2, g3⟩ := H₁ F ha hr
  have hUR : upperR F ⊆ region F := inter_subset_left
  have hcont : ContinuousOn F.f (Ico (-(F.foot * Real.cos F.θ)) δ) :=
    g3.continuousOn.mono (Ico_subset_Ico_right e₁)
  have hopen : ∀ x ∈ upperR F, ‖x‖ < δ → upperR F ∩ Metric.ball 0 δ ∈ 𝓝 x := by
    -- the same argument as `Local.isOpen`, before `Local` is available
    intro x hx hb
    obtain ⟨k1, k2, k3, k4⟩ := mem_upperR.1 hx
    have hT : dot x (tauV F.θ) < δ := (le_abs_self _).trans_lt ((abs_dot_tau _ _).trans_lt hb)
    have cT := (continuous_dot_left (tauV F.θ)).continuousAt (x := x)
    have cS := (continuous_dot_left (nuV F.θ)).continuousAt (x := x)
    have cf' : ContinuousAt (fun y => F.f (dot y (tauV F.θ))) x :=
      ContinuousAt.comp (f := fun y => dot y (tauV F.θ)) (g := F.f)
        (hcont.continuousAt (Ico_mem_nhds k3 hT)) cT
    refine inter_mem ?_ (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb))
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds k1),
      cS.eventually (lt_mem_nhds k2), cT.eventually (lt_mem_nhds k3),
      (cf'.sub cS).eventually (lt_mem_nhds (sub_pos.2 k4))] with y a b c d
    exact mem_upperR.2 ⟨a, b, c, sub_pos.1 d⟩
  have hUo : IsOpen (upperR F ∩ Metric.ball 0 δ) := isOpen_iff_mem_nhds.2 fun x hx =>
    hopen x hx.1 (mem_ball_zero_iff.1 hx.2)
  exact
    { angle_pos := by linarith [hr.1]
      angle_lt := hr.2.1
      foot_pos := hr.2.2
      graph := fun T a b => g1 T a (b.trans_le e₁)
      foot_val := g2
      contf := hcont
      contφ := fun x hx hxδ => by
        have hb : Metric.ball (0 : ℂ) δ ∈ 𝓝 x :=
          Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxδ)
        have hl : LipschitzOnWith ⟨L, hL⟩ F.φ (closure (upperR F) ∩ Metric.ball 0 δ) :=
          LipschitzOnWith.of_dist_le_mul fun a ha' b hb' => by
            rw [Real.dist_eq, dist_eq_norm]
            exact H₂ F ha hr a (closure_mono hUR ha'.1)
              ((mem_ball_zero_iff.1 ha'.2).trans_le e₂) b (closure_mono hUR hb'.1)
              ((mem_ball_zero_iff.1 hb'.2).trans_le e₂)
        exact (hl.continuousOn x ⟨hx, mem_ball_zero_iff.2 hxδ⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hb))
      eqn := fun x hx hxδ => by
        have hb : ∀ y ∈ upperR F ∩ Metric.ball 0 δ, ‖y‖ < δ := fun y hy =>
          mem_ball_zero_iff.1 hy.2
        exact eqn_zero hγ (H₄ F ha hr) hUo (fun y hy => hUR hy.1)
          (fun y hy => (hb y hy).trans_le e₄)
          (fun y hy => (H₃ F ha hr y (hUR hy.1) ((hb y hy).trans_le e₃)).1)
          (fun y hy => hm.trans_le (H₆ F ha hr y (hUR hy.1) ((hb y hy).trans_le e₆)).1)
          ⟨hx, mem_ball_zero_iff.2 hxδ⟩
      dens := fun x hx hxδ => by
        obtain ⟨a, b⟩ := H₆ F ha hr x (hUR hx) (hxδ.trans_le e₆)
        exact ⟨a, b.trans (le_max_left _ _)⟩
      mach := fun x hx hxδ => H₇ F ha hr x (hUR hx) (hxδ.trans_le e₇)
      order := fun x hx hxδ => H₈ F ha hr x (hUR hx) (hxδ.trans_le e₈)
      smooth := fun x hx hxδ => (H₉ F ha hr).1 x hx (hxδ.trans_le e₉)
      smooth_shock := fun x hx hi hxδ => (H₉ F ha hr).2 x hx hi (hxδ.trans_le e₉)
      slip_wedge := fun x hi hS hxδ => (H₁₀ F ha hr).1 x hi hS (hxδ.trans_le e₁₀)
      slip_axis := fun t t1 t2 hxδ => (H₁₀ F ha hr).2 t t1 t2 (hxδ.trans_le e₁₀)
      trace := fun x hx _ hxδ => H₅ F ha hr x hx (hxδ.trans_le e₅)
      flux := fun x hx hi hxδ => H₁₁ F ha hr x hx hi (hxδ.trans_le e₁₁)
      vertex := (vertex F ha hr.2.2).mono_left (nhdsWithin_mono _ hUR)
      normal := by
        obtain ⟨n1, p, n2, n3, n4⟩ := normal F ha hr.2.2
        refine ⟨?_, p, n2.mono_left (nhdsWithin_mono _ hUR), n3, n4⟩
        rw [n1, phi1, footPt, Complex.norm_real, Real.norm_eq_abs, sq_abs, ofReal_re]; ring }

/-- **`UniformEllipticity` is a theorem**: a margin in `M < 1` near the vertex, uniform over the
family, from conditions on each solution and uniform density and Lipschitz bounds. It replaces the
citation of [B] Proposition 15.6.2. -/
theorem uniformEllipticity_of_inputs (hγ : 1 < γ) (hu : 1 < u) (h0 : 0 ≤ θd) (Adm : Flow → Prop)
    (graph : GraphStructure Adm θd) (lipschitz : LipschitzBound Adm θd)
    (regularity : InteriorRegularity Adm θd) (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot γ u Adm) (weak : WeakEquation γ u Adm θd)
    (trace : ShockTrace u Adm θd) (density : DensityBounds γ u Adm θd)
    (elliptic : EllipticEach γ u Adm θd) (below : BelowIncident u Adm θd)
    (closed : ClosedRegularity Adm θd) (slip : SlipOnWalls Adm θd)
    (flux : MassFluxOnShock γ u Adm θd) (even : EvenInAxis Adm) :
    UniformEllipticity γ u Adm θd := by
  intro σ hσ
  obtain ⟨δ, hδ, cl, hcl, Cm, hCm, H⟩ := exists_local hγ h0 Adm graph lipschitz regularity vertex
    normal weak trace density elliptic below closed slip flux hσ
  obtain ⟨d, hd, hreg⟩ := regularity σ hσ
  set R := min (min (δ / 2) d) ((u - 1) / 2) with hRd
  have hR : 0 < R := lt_min (lt_min (by linarith) hd) (by linarith)
  have hRd' : R ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hRδ : R < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hRu : R ≤ (u - 1) / 2 := min_le_right _ _
  have hη : 0 < ((u + 1) / 2) ^ 2 - 1 := by nlinarith
  have hup : ∀ x : ℂ, ‖x‖ ≤ R → 1 + (((u + 1) / 2) ^ 2 - 1) ≤ ‖up u x‖ ^ 2 := by
    intro x hx
    have h1 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h2 := norm_sub_norm_le (u : ℂ) x
    rw [h1] at h2
    have h3 : (u + 1) / 2 ≤ ‖up u x‖ := by rw [up]; linarith
    have := pow_le_pow_left₀ (by linarith) h3 2
    linarith
  obtain ⟨ε, hε, hε1, hmain⟩ := one_flow (γ := γ) hγ hu hcl hCm hR hη hup
  refine ⟨R / 2, by linarith, ε / 4, by linarith, by linarith, fun F ha hr => ?_⟩
  have hF := H F ha hr
  -- the upper half
  have up1 : ∀ x ∈ upperR F, ‖x‖ < R / 2 →
      ‖grad F.φ x‖ ^ 2 ≤ (1 - ε / 4) ^ 2 * cs γ u F.φ x := by
    intro x hx hxR
    have h1 := hmain F δ hRδ hF x hx (by linarith)
    have hc := hcl.trans_le (hF.dens x hx (by linarith)).1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    have h2 : ‖x‖ ^ 2 / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg x) hxR.le 2
      linarith
    have h3 : ε * (3 / 4) ≤ ε * (1 - ‖x‖ ^ 2 / R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    nlinarith
  -- up to the axis
  have up2 : ∀ x ∈ region F, 0 ≤ x.im → ‖x‖ < R / 2 → 0 ≤ cs γ u F.φ x ∧
      ‖grad F.φ x‖ ^ 2 ≤ (1 - ε / 4) ^ 2 * cs γ u F.φ x := by
    intro x hx hi hxR
    rcases hi.eq_or_lt with hi | hi
    · have hxδ : ‖x‖ < δ := by linarith
      have hc : 0 < Real.cos F.θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hF.angle_pos, Real.pi_pos], hF.angle_lt⟩
      have hs : 0 < Real.sin F.θ :=
        Real.sin_pos_of_pos_of_lt_pi hF.angle_pos (by linarith [Real.pi_pos, hF.angle_lt])
      have hre : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hi.symm]
      have hx' := hx
      rw [region, mem_ofPred_eq, coordT, coordS, ← hi, abs_zero] at hx'
      obtain ⟨a1, a2, -⟩ := hx'
      have b1 : x.re < 0 := by
        by_contra hcon; have := mul_nonneg (not_lt.1 hcon) hs.le; linarith
      have b2 : -F.foot < x.re := by
        by_contra hcon; have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hc.le; linarith
      have hcl' : x ∈ closure (upperR F) := by
        rw [hre]; exact (hF.axis_facts b2 b1 (by rwa [← hre])).2
      have hne : (𝓝[upperR F] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl'
      have hC2 : ContDiffAt ℝ 2 F.φ x := (hreg F ha hr x hx (by linarith)).1
      have cc : ContinuousAt (cs γ u F.φ) x := (contDiffAt_soundSq hC2).continuousAt
      have cg : ContinuousAt (fun y => ‖grad F.φ y‖ ^ 2) x := by
        simp only [norm_grad_sq]
        exact (((contDiffAt_fderiv_apply hC2 1).continuousAt).pow 2).add
          (((contDiffAt_fderiv_apply hC2 I).continuousAt).pow 2)
      have hb : ∀ᶠ y in 𝓝[upperR F] x, y ∈ upperR F ∧ ‖y‖ < R / 2 :=
        Filter.Eventually.and self_mem_nhdsWithin
          ((continuous_norm.continuousAt.eventually (gt_mem_nhds hxR)).filter_mono
            nhdsWithin_le_nhds)
      exact ⟨ge_of_tendsto (cc.tendsto.mono_left nhdsWithin_le_nhds)
          (hb.mono fun y hy => hcl.le.trans (hF.dens y hy.1 (by linarith [hy.2])).1),
        le_of_tendsto_of_tendsto (cg.tendsto.mono_left nhdsWithin_le_nhds)
          ((cc.tendsto.mono_left nhdsWithin_le_nhds).const_mul _)
          (hb.mono fun y hy => up1 y hy.1 hy.2)⟩
    · exact ⟨hcl.le.trans (hF.dens x ⟨hx, hi⟩ (by linarith)).1, up1 x ⟨hx, hi⟩ hxR⟩
  intro x hx hxR
  rcases le_or_gt 0 x.im with hi | hi
  · exact up2 x hx hi hxR
  · have hx' : cj x ∈ region F := (mem_region_cj F x).2 hx
    have hi' : 0 < (cj x).im := by rw [cj_im]; linarith
    have hn : ‖cj x‖ < R / 2 := by rwa [norm_cj]
    have hnh : upperR F ∈ 𝓝 (cj x) :=
      (hF.nhds_open (by linarith : ‖cj x‖ < δ)).self_of_nhds ⟨hx', hi'⟩
    have hev : F.φ =ᶠ[𝓝 x] F.φ ∘ cj := by
      filter_upwards [cj.continuous.continuousAt.eventually hnh] with y hy
      exact (even F ha y ((mem_region_cj F y).1 hy.1)).symm
    have hg : grad F.φ x = cj (grad F.φ (cj x)) := by
      rw [← grad_cj]; simp only [grad, hev.fderiv_eq]
    have := up2 _ hx' hi'.le hn
    rw [hg, norm_cj, ← even F ha x hx]
    exact this

end MachBound
