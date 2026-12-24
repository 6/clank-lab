import CriticalAngle

/-! # The final statements

`Data` holds `γ > 1`, the densities `ρ₁ > ρ₀ > 0`, the speed `u₁ > 0` behind the incident shock and its position `ξ₀`,
in any units; `Data.c₁sq = ρ₁^(γ-1)` is `c₁²`. `Data.θd` is the detachment angle of the local theory at the reflection
point, `Data.θs` the steady detachment angle of the stream `(u₁, 0)`, `θc` the critical angle, and `Admissible D θ` an
admissible solution for the wedge angle `θ`. [B] is the monograph of Chen and Feldman, quoted in
`CriticalAngle/Cited.lean`.

Published theorems that a proof uses are explicit hypotheses of the statement, one binder each: `Cited.LocalTheory` and so on
are their statements, in `CriticalAngle/Cited.lean`. No axiom is declared; every theorem rests on `propext`,
`Classical.choice` and `Quot.sound` only, which `Checks.lean` checks. -/

open DetachedShock CriticalAngle Filter Topology

/-- **Theorem 1 (a), the critical angle.** If the flow behind the incident shock is supersonic, `u₁ > c₁`, then the critical angle of
[B] Definition 15.7.3 is the larger of the detachment angle and the steady detachment angle. The hypotheses are
eleven of the thirteen cited theorems of `CriticalAngle/Cited.lean`. -/
theorem critical_angle
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (critical_lt : Cited.CriticalLt)
    (existence : Cited.Existence) (shock_is_graph : Cited.ShockIsGraph)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) : θc D = max D.θd D.θs :=
  critical_eq ⟨localTheory, point_P₁, shock_is_graph, lipschitz, weak_solution⟩ critical_lt existence shock_above_axis
    shock_off_wedge interiorEstimate_one reshetnyak D hu

/-- **Theorem 1 (b), existence.** An admissible solution exists for every wedge angle in `(max(θ_d, θ_s), π/2)`. The same
hypotheses. -/
theorem admissible_above
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (critical_lt : Cited.CriticalLt)
    (existence : Cited.Existence) (shock_is_graph : Cited.ShockIsGraph)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ}
    (hθ : max D.θd D.θs < θ) (hθ' : θ < Real.pi / 2) : Nonempty (Admissible D θ) :=
  existence D ⟨by
    rwa [critical_angle localTheory point_P₁ critical_lt existence shock_is_graph shock_above_axis shock_off_wedge
      lipschitz weak_solution interiorEstimate_one reshetnyak D hu], hθ'⟩

/-- **Nonexistence.** No regular reflection whose shock is detached from the wedge vertex exists for a wedge angle
`θ ≤ θ_s`. No cited theorem is a hypothesis. -/
theorem no_detached (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ ≤ D.θs) : IsEmpty (DetachedReflection D θ) :=
  theorem4 D hu hθ0 (hθ.trans_lt (θs_lt_pi_div_two D)) hθ

/-- **Theorem 1 (c).** If `u₁ > c₁`, there is no admissible solution for a wedge angle `θ_d < θ ≤ θ_s`. No cited theorem is a
hypothesis. -/
theorem no_admissible (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθd : D.θd < θ) (hθ : θ ≤ D.θs) :
    IsEmpty (Admissible D θ) :=
  ⟨fun R => (no_detached D hu (D.θd_nonneg.trans_lt hθd) hθ).false R.toDetachedReflection⟩

/-- **The steady detachment angle** as the largest turning angle on the whole shock polar (`Data.θs`) and on its subsonic
part (`thetaS`, in the units `ρ₁ = c₁ = 1`) is one number. No cited theorem is a hypothesis. -/
theorem steady_angle (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) :
    D.θs = WedgeShock.thetaS D.γ (D.u₁ / Real.sqrt D.c₁sq) := steady_eq D hu

/-- **Lemma 4.** Let `u₁ > c₁`, and let `ϕⁱ` be admissible solutions with wedge angles `θⁱ → θ` in `(θ_d, π/2)` and `P₂ⁱ → P₃ = 0`. The
set `E` of limits of their velocities at the vertex is compact, lies in a closed disk about `0` of steady subsonic velocities,
and `∂E ⊂ A ∪ V`. Here `E`, `A`, `V` are `limitVelocities`, `shockVelocities`, `wedgeLines θ`. -/
theorem limit_velocities_boundary
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (shock_is_graph : Cited.ShockIsGraph)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hθ : θ ∈ Set.Ioo D.θd (Real.pi / 2)) {θi : ℕ → ℝ}
    (hθi : ∀ i, θi i ∈ Set.Ioo D.θd (Real.pi / 2)) (hlim : Tendsto θi atTop (𝓝 θ))
    (R : ∀ i, Admissible D (θi i)) (hP : Tendsto (fun i => (R i).P₂) atTop (𝓝 0)) :
    IsCompact (limitVelocities R) ∧ (∃ r, SubsonicDisk D r ∧ limitVelocities R ⊆ Metric.closedBall 0 r) ∧
      frontier (limitVelocities R) ⊆ shockVelocities D ∪ wedgeLines θ := by
  obtain ⟨r, h1, h2, h3, h4⟩ := lemma4 ⟨localTheory, point_P₁, shock_is_graph, lipschitz, weak_solution⟩
    interiorEstimate_one reshetnyak D hu hθ hθi hlim R hP
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset h3 h2, ⟨r, h1, h2⟩, h4⟩

/-- **Lemma 5.** Let `u₁ > c₁` and `θ_s < θ < π/2`. Then `A ∩ V = ∅`, and every compact set `E` in a closed disk about `0` of steady
subsonic velocities with `∂E ⊂ A ∪ V` lies in `A ∪ V`. By Lemma 4 this applies to the set `E` there. No cited theorem is a
hypothesis. -/
theorem limit_velocities_subset (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) {θ : ℝ} (hs : D.θs < θ) (hθ : θ < Real.pi / 2) :
    Disjoint (shockVelocities D) (wedgeLines θ) ∧
      ∀ (r : ℝ) (E : Set ℂ), SubsonicDisk D r → IsCompact E → E ⊆ Metric.closedBall 0 r →
        frontier E ⊆ shockVelocities D ∪ wedgeLines θ → E ⊆ shockVelocities D ∪ wedgeLines θ :=
  ⟨(lemma5 D hu hs hθ).1, fun r E hr hE => (lemma5 D hu hs hθ).2 r hr E hE.isClosed⟩

/-- **The inequality behind Corollary 2.** For `γ ≥ 7/5` and `u₁ > c₁`, `θ_s < π/4 ≤ θ_d`. By hand: a shock with density
ratio `T` turns a stream by an angle of tangent at most `(T - 1)/(2√T)`. Of [B] Theorem 7.1.1 only the existence of an angle
above which there are two states (2) is used; it makes `θ_d` the infimum of a nonempty set. -/
theorem angles_separated (localTheory : Cited.LocalTheory) (D : Data) (hγ : 7 / 5 ≤ D.γ)
    (hu : D.c₁sq < D.u₁ ^ 2) : D.θs < Real.pi / 4 ∧ Real.pi / 4 ≤ D.θd :=
  ⟨θs_lt_pi_div_four D hγ, pi_div_four_le_θd D hγ hu (twoStateAngles_nonempty localTheory D)⟩

/-- **Corollary 2, the case `u₁ > c₁`.** For `γ ≥ 7/5` the critical angle is the detachment angle. The hypotheses are the
same eleven as in `critical_angle`. -/
theorem critical_eq_detachment_supersonic
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (critical_lt : Cited.CriticalLt)
    (existence : Cited.Existence) (shock_is_graph : Cited.ShockIsGraph)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (D : Data) (hγ : 7 / 5 ≤ D.γ) (hu : D.c₁sq < D.u₁ ^ 2) : θc D = D.θd := by
  have h := angles_separated localTheory D hγ hu
  rw [critical_angle localTheory point_P₁ critical_lt existence shock_is_graph shock_above_axis shock_off_wedge
      lipschitz weak_solution interiorEstimate_one reshetnyak D hu]
  exact max_eq_left (h.1.trans_le h.2).le

/-- **Corollary 2.** For `γ ≥ 7/5` the critical angle is the detachment angle, for all densities `ρ₁ > ρ₀ > 0`. The case
`u₁ ≤ c₁` is the twelfth hypothesis, [B] Lemma 15.7.4 (ii). -/
theorem critical_eq_detachment
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (critical_lt : Cited.CriticalLt)
    (existence : Cited.Existence) (shock_is_graph : Cited.ShockIsGraph)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (critical_eq_of_subsonic : Cited.CriticalEqOfSubsonic)
    (D : Data) (hγ : 7 / 5 ≤ D.γ) : θc D = D.θd := by
  rcases le_or_gt (D.u₁ ^ 2) D.c₁sq with hu | hu
  · exact critical_eq_of_subsonic D hu
  · exact critical_eq_detachment_supersonic localTheory point_P₁ critical_lt existence shock_is_graph shock_above_axis shock_off_wedge
      lipschitz weak_solution interiorEstimate_one reshetnyak D hγ hu

/-- **Corollary 3, the angles.** For `γ = 5/4` and `ρ₀/ρ₁ ≤ 2⁻⁴⁰`, in any units, `u₁ > c₁` and `θ_d < π/4 < θ_s`. No cited theorem
is a hypothesis. -/
theorem strong_shock_angles (D : Data) (hγ : D.γ = 5 / 4) (hρ : D.ρ₀ / D.ρ₁ ≤ (1 / 2) ^ 40) :
    D.c₁sq < D.u₁ ^ 2 ∧ D.θd < Real.pi / 4 ∧ Real.pi / 4 < D.θs := strong_shock D hγ hρ

/-- **Corollary 3.** For `γ = 5/4` and `ρ₀/ρ₁ ≤ 2⁻⁴⁰`, `u₁ > c₁` and `θ_d < π/4 < θ_s = θ_c`, and at the critical angle there is a regular
reflection whose shock is attached to the wedge vertex. Existence of the attached solution is [B] Theorem 2.6.9, a hypothesis
next to the eleven of `critical_angle`; its condition `θ_d < θ_c` is what is proved here. -/
theorem attached_at_critical
    (localTheory : Cited.LocalTheory) (point_P₁ : Cited.PointP₁) (critical_lt : Cited.CriticalLt)
    (existence : Cited.Existence) (shock_is_graph : Cited.ShockIsGraph)
    (shock_above_axis : Cited.ShockAboveAxis) (shock_off_wedge : Cited.ShockOffWedge)
    (lipschitz : Cited.LipschitzEstimate) (weak_solution : Cited.WeakSolution)
    (interiorEstimate_one : Cited.InteriorEstimateOne) (reshetnyak : Cited.Reshetnyak)
    (attached_solution : Cited.AttachedSolution)
    (D : Data) (hγ : D.γ = 5 / 4) (hρ : D.ρ₀ / D.ρ₁ ≤ (1 / 2) ^ 40) :
    D.c₁sq < D.u₁ ^ 2 ∧ D.θd < Real.pi / 4 ∧ Real.pi / 4 < D.θs ∧ θc D = D.θs ∧
      Nonempty (AttachedReflection D (θc D)) := by
  obtain ⟨hu, h1, h2⟩ := strong_shock_angles D hγ hρ
  have h := critical_angle localTheory point_P₁ critical_lt existence shock_is_graph shock_above_axis shock_off_wedge
    lipschitz weak_solution interiorEstimate_one reshetnyak D hu
  rw [max_eq_right (h1.trans h2).le] at h
  exact ⟨hu, h1, h2, h, attached_solution D hu (by rw [h]; exact h1.trans h2)⟩

/-- **An example** with `θ_d < π/4 < θ_s`: `γ = 5/4`, `ρ₀/ρ₁ = 2⁻⁴⁰`. No cited theorem is a hypothesis. -/
theorem example_angles : Example.D.γ = 5 / 4 ∧ Example.D.ρ₁ = 1 ∧ Example.D.ρ₀ = (1 / 2) ^ 40 ∧
    1 < Example.D.u₁ ∧ Example.D.θd < Real.pi / 4 ∧ Real.pi / 4 < Example.D.θs :=
  ⟨rfl, rfl, rfl, by nlinarith [Example.isStrong.u₁_sq_gt, Example.D.u₁_pos], Example.isStrong.θd_lt, Example.isStrong.lt_θs⟩
