import WedgeShock.Boundary
import WedgeShock.Mirror
import WedgeShock.Main

/-! # `BlowUpCompactness` from the cited inputs, and Theorem 1 without it -/

open Set Filter Topology Complex

namespace WedgeShock

variable {γ u θ δ μ : ℝ} {K L : NNReal}

/-- The blow-up for centres in the closed upper half. -/
theorem ZoomPDE.exists_blowUp (hγ : 1 < γ) (hest : InteriorEstimate) {F : ℕ → Flow}
    {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ} (h : ZoomPDE γ u θ δ μ K L F g x) :
    ∃ (k : ℕ → ℕ) (G : Set ℂ) (ψ : ℂ → ℝ), StrictMono k ∧ IsBlowUp γ u θ G ψ ∧
      ∀ y ∈ G, (∀ᶠ n in atTop, zoomPt F x (k n) y ∈ region (F (k n))) ∧
        Tendsto (fun n => grad (F (k n)).φ (zoomPt F x (k n) y)) atTop (𝓝 (grad ψ y)) := by
  choose Ψe hL h0 he using h.exists_ext
  obtain ⟨k₁, Ψ, hk₁, hΨL, hΨt⟩ := exists_subseq_lipschitz hL 0 (M := 0)
    (fun n => by rw [h0, abs_zero])
  have h1 := h.comp hk₁.tendsto_atTop
  obtain ⟨k₂, hk₂, hpiece⟩ := h1.zoom.exists_piece
  have h2 := h1.comp hk₂.tendsto_atTop
  set F' := (F ∘ k₁) ∘ k₂ with hF'
  set x' := (x ∘ k₁) ∘ k₂ with hx'
  have he' : ∀ n y, zoomPt F' x' n y ∈ closure (region (F' n)) → ‖zoomPt F' x' n y‖ < δ →
      psi F' x' n y = Ψe (k₁ (k₂ n)) y := fun n y a b => he (k₁ (k₂ n)) y a b
  have hlim : ∀ y, Tendsto (fun n => Ψe (k₁ (k₂ n)) y) atTop (𝓝 (Ψ y)) := fun y =>
    (hΨt y).comp hk₂.tendsto_atTop
  have hΨ : ∀ y ∈ Zoom.Dom F' x', Tendsto (fun n => psi F' x' n y) atTop (𝓝 (Ψ y)) := by
    intro y hy
    refine (hlim y).congr' ?_
    filter_upwards [Zoom.Dom_eventually hy, h2.zoom_ball ‖y‖] with n a b
    exact (he' n y (subset_closure a) (b y le_rfl)).symm
  have hsub := Zoom.Comp_subset F' x'
  refine ⟨k₁ ∘ k₂, Zoom.Comp F' x', Ψ, hk₁.comp hk₂, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact
      { isOpen := Zoom.isOpen_Comp _ _
        isConnected := h2.zoom.isConnected_Comp
        zero_mem := h2.zoom.zero_mem_Comp
        contDiff := fun y hy => (h2.interior_limit hγ hest hΨ (hsub hy)).1.contDiffWithinAt
        equation := fun y hy => (h2.interior_limit hγ hest hΨ (hsub hy)).2.2
        piece := by
          rcases hpiece with ⟨H, O, hs⟩ | ⟨p, O, hw⟩
          · exact Or.inr (h2.hasShockPiece hγ hest (fun n => hL _) hΨL.continuous he' hlim hΨ hs)
          · exact Or.inl (h2.hasWedgePiece hγ hest hΨ hw) }
  · exact Zoom.Dom_eventually (hsub hy)
  · exact (h2.interior_limit hγ hest hΨ (hsub hy)).2.1

/-- What is known of one flow near the vertex, with uniform constants. -/
structure FlowData (γ u δ μ : ℝ) (K L : NNReal) (F : Flow) : Prop where
  angle_pos : 0 < F.θ
  angle_lt : F.θ < Real.pi / 2
  foot_pos : 0 < F.foot
  graph : GraphAt δ F
  foot_val : F.f (-(F.foot * Real.cos F.θ)) = F.foot * Real.sin F.θ
  lipf : LipschitzOnWith K F.f (Ico (-(F.foot * Real.cos F.θ)) δ)
  lip : ∀ a ∈ closure (region F), ‖a‖ < δ → ∀ b ∈ closure (region F), ‖b‖ < δ →
    |F.φ a - F.φ b| ≤ L * ‖a - b‖
  ell : ∀ a ∈ region F, ‖a‖ < δ → 0 ≤ pseudoSoundSq γ u ‖grad F.φ a‖ (F.φ a) ∧
    ‖grad F.φ a‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖grad F.φ a‖ (F.φ a)
  reg : ∀ a ∈ region F, ‖a‖ < δ → ContDiffAt ℝ 2 F.φ a ∧
    ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ (fderiv ℝ F.φ)) U
  weak : WeakAt γ u δ F
  trace : TraceAt u δ F

theorem FlowData.mirror {F : Flow} (h : FlowData γ u δ μ K L F) :
    FlowData γ u δ μ K L F.mirror where
  angle_pos := h.angle_pos
  angle_lt := h.angle_lt
  foot_pos := h.foot_pos
  graph := h.graph
  foot_val := h.foot_val
  lipf := h.lipf
  lip a ha haδ b hb hbδ := by
    have h1 := h.lip (cj a) (mem_closure_region_cj F ha) (by rwa [norm_cj]) (cj b)
      (mem_closure_region_cj F hb) (by rwa [norm_cj])
    rw [← cj_sub, norm_cj] at h1
    exact h1
  ell a ha haδ := by
    have h1 := h.ell (cj a) ((mem_region_cj F a).2 ha) (by rwa [norm_cj])
    have e1 : grad F.mirror.φ a = cj (grad F.φ (cj a)) := grad_cj F.φ a
    rw [e1, norm_cj]
    exact h1
  reg a ha haδ := reg_mirror (h.reg (cj a) ((mem_region_cj F a).2 ha) (by rwa [norm_cj]))
  weak := weakAt_mirror h.weak
  trace := traceAt_mirror h.trace

theorem exists_zoomPDE (hδ : 0 < δ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) {F : ℕ → Flow} {x : ℕ → ℂ} (hF : ∀ n, FlowData γ u δ μ K L (F n))
    (hθ : Tendsto (fun n => (F n).θ) atTop (𝓝 θ)) (hx : ∀ n, x n ∈ region (F n))
    (him : ∀ n, 0 ≤ (x n).im) (hxs : ∀ n, ‖x n‖ < δ / 4) (hx0 : Tendsto x atTop (𝓝 0))
    (hφ : Tendsto (fun n => (F n).φ (x n)) atTop (𝓝 0)) :
    ∃ g, ZoomPDE γ u θ δ μ K L F g x := by
  choose g hgL hge using fun n => (hF n).lipf.extend_real
  refine ⟨g, ⟨⟨h0, h1, hδ, fun n => (hF n).angle_pos, fun n => (hF n).angle_lt, hθ,
    fun n => (hF n).foot_pos, fun n => (hF n).graph, hgL, fun n T hT => (hge n hT).symm,
    fun n => ?_, hx, him, hxs, hx0⟩, hμ0, hμ1, fun n => (hF n).lip, fun n => (hF n).ell,
    fun n => (hF n).reg, fun n => (hF n).weak, fun n => (hF n).trace, hφ⟩⟩
  have hc : 0 < Real.cos (F n).θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(hF n).angle_pos, Real.pi_pos], (hF n).angle_lt⟩
  have hfc := mul_pos (hF n).foot_pos hc
  rw [← (hF n).foot_val]
  exact (hge n ⟨le_rfl, by linarith⟩).symm

/-- The conclusion of `BlowUpCompactness` for one sequence. -/
def HasBlowUp (γ u θ : ℝ) (F : ℕ → Flow) (x : ℕ → ℂ) (q : ℂ) : Prop :=
  ∃ (G : Set ℂ) (ψ : ℂ → ℝ), IsBlowUp γ u θ G ψ ∧ grad ψ 0 = q ∧
    ∃ (k : ℕ → ℕ) (R : ℕ → ℝ), StrictMono k ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
      ∀ y ∈ G, (∀ᶠ n in atTop, x (k n) + R n * y ∈ region (F (k n))) ∧
        Tendsto (fun n => grad (F (k n)).φ (x (k n) + R n * y)) atTop (𝓝 (grad ψ y))

theorem HasBlowUp.of_comp {F : ℕ → Flow} {x : ℕ → ℂ} {q : ℂ} {k₀ : ℕ → ℕ} (hk₀ : StrictMono k₀)
    (h : HasBlowUp γ u θ (fun n => F (k₀ n)) (fun n => x (k₀ n)) q) : HasBlowUp γ u θ F x q := by
  obtain ⟨G, ψ, h1, h2, k, R, h3, h4, h5, h6⟩ := h
  exact ⟨G, ψ, h1, h2, fun n => k₀ (k n), R, hk₀.comp h3, h4, h5, h6⟩

theorem hasBlowUp_upper (hγ : 1 < γ) (estimate : InteriorEstimate)
    (hδ : 0 < δ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) {F : ℕ → Flow} {x : ℕ → ℂ} (hF : ∀ n, FlowData γ u δ μ K L (F n))
    (hθ : Tendsto (fun n => (F n).θ) atTop (𝓝 θ)) (hx : ∀ n, x n ∈ region (F n))
    (him : ∀ n, 0 ≤ (x n).im) (hxs : ∀ n, ‖x n‖ < δ / 4) (hx0 : Tendsto x atTop (𝓝 0))
    (hφ : Tendsto (fun n => (F n).φ (x n)) atTop (𝓝 0)) {q : ℂ}
    (hq : Tendsto (fun n => grad (F n).φ (x n)) atTop (𝓝 q)) : HasBlowUp γ u θ F x q := by
  obtain ⟨g, hz⟩ := exists_zoomPDE hδ hμ0 hμ1 h0 h1 hF hθ hx him hxs hx0 hφ
  obtain ⟨k, G, ψ, hkm, hB, hG⟩ := hz.exists_blowUp hγ estimate
  refine ⟨G, ψ, hB, ?_, k, fun n => clearance (F (k n)) (x (k n)),
    hkm, fun n => hz.zoom.clearance_pos _,
    hz.zoom.clearance_tendsto.comp hkm.tendsto_atTop, hG⟩
  refine tendsto_nhds_unique (hG 0 hB.zero_mem).2 ?_
  refine (hq.comp hkm.tendsto_atTop).congr fun n => ?_
  simp only [Function.comp, zoomPt, mul_zero, add_zero]

/-- The mirror image of a blow-up of the mirrored flows. -/
theorem HasBlowUp.mirror {F : ℕ → Flow} {x : ℕ → ℂ} {q : ℂ}
    (h : HasBlowUp γ u θ (fun n => (F n).mirror) (fun n => cj (x n)) (cj q)) :
    HasBlowUp γ u θ F x q := by
  obtain ⟨G, ψ, h1, h2, k, R, h3, h4, h5, h6⟩ := h
  refine ⟨cj ⁻¹' G, ψ ∘ cj, h1.mirror, ?_, k, R, h3, h4, h5, fun y hy => ?_⟩
  · rw [grad_cj, map_zero, h2, cj_cj]
  · obtain ⟨a1, a2⟩ := h6 (cj y) hy
    have e1 : ∀ n, cj (x (k n)) + R n * cj y = cj (x (k n) + R n * y) := fun n =>
      (cj_affine _ _ _).symm
    simp only [e1] at a1 a2
    refine ⟨a1.mono fun n hn => (mem_region_cj _ _).1 hn, ?_⟩
    rw [grad_cj]
    refine ((cj.continuous.tendsto _).comp a2).congr fun n => ?_
    show cj (grad ((F (k n)).φ ∘ cj) _) = _
    rw [grad_cj, cj_cj, cj_cj]

/-- The blow-up, for centres on either side of the axis. -/
theorem hasBlowUp (hγ : 1 < γ) (estimate : InteriorEstimate)
    (hδ : 0 < δ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) {F : ℕ → Flow} {x : ℕ → ℂ}
    (hF : ∀ᶠ n in atTop, FlowData γ u δ μ K L (F n))
    (hθ : Tendsto (fun n => (F n).θ) atTop (𝓝 θ)) (hx : ∀ n, x n ∈ region (F n))
    (hx0 : Tendsto x atTop (𝓝 0))
    (hφ : Tendsto (fun n => (F n).φ (x n)) atTop (𝓝 0)) {q : ℂ}
    (hq : Tendsto (fun n => grad (F n).φ (x n)) atTop (𝓝 q)) : HasBlowUp γ u θ F x q := by
  have hgood : ∀ᶠ n in atTop, FlowData γ u δ μ K L (F n) ∧ ‖x n‖ < δ / 4 := by
    have h2 := hx0.norm
    rw [norm_zero] at h2
    exact hF.and (h2.eventually (gt_mem_nhds (by positivity)))
  by_cases hup : ∃ᶠ n in atTop, 0 ≤ (x n).im
  · obtain ⟨k₀, hk₀, hk⟩ := extraction_of_frequently_atTop (hup.and_eventually hgood)
    have ht := hk₀.tendsto_atTop
    exact .of_comp hk₀ (hasBlowUp_upper hγ estimate hδ hμ0 hμ1 h0 h1 (fun n => (hk n).2.1)
      (hθ.comp ht) (fun n => hx _) (fun n => (hk n).1) (fun n => (hk n).2.2) (hx0.comp ht)
      (hφ.comp ht) (hq.comp ht))
  · have hlow : ∀ᶠ n in atTop, (x n).im < 0 := by
      rw [not_frequently] at hup
      exact hup.mono fun n hn => not_le.1 hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlow.and hgood)
    have hk₀ : StrictMono fun n => n + N := fun a b h => Nat.add_lt_add_right h N
    have hk := fun n => hN (n + N) (Nat.le_add_left _ _)
    have ht := hk₀.tendsto_atTop
    have hx0' : Tendsto (fun n => cj (x (n + N))) atTop (𝓝 0) := by
      have := (cj.continuous.tendsto 0).comp (hx0.comp ht)
      rwa [map_zero] at this
    refine .of_comp hk₀ (.mirror (hasBlowUp_upper hγ estimate hδ hμ0 hμ1 h0 h1
      (fun n => (hk n).2.1.mirror) (hθ.comp ht) (fun n => (mem_region_cj _ _).2 (hx _))
      (fun n => by rw [cj_im]; linarith [(hk n).1])
      (fun n => by rw [norm_cj]; exact (hk n).2.2) hx0' ?_ ?_))
    · refine (hφ.comp ht).congr fun n => ?_
      show (F (n + N)).φ (x (n + N)) = (F (n + N)).φ (cj (cj (x (n + N))))
      rw [cj_cj]
    · refine ((cj.continuous.tendsto _).comp (hq.comp ht)).congr fun n => ?_
      show cj (grad (F (n + N)).φ (x (n + N))) = grad ((F (n + N)).φ ∘ cj) (cj (x (n + N)))
      rw [grad_cj, cj_cj]

/-- The cited inputs give uniform data on each angle range. -/
theorem exists_flowData {θd σ : ℝ} (hσ : 0 < σ) (Adm : Flow → Prop)
    (graph : GraphStructure Adm θd)
    (lipschitz : LipschitzBound Adm θd)
    (ellipticity : UniformEllipticity γ u Adm θd)
    (regularity : InteriorRegularity Adm θd)
    (weak : WeakEquation γ u Adm θd)
    (trace : ShockTrace u Adm θd) :
    ∃ (δ μ : ℝ) (K L : NNReal), 0 < δ ∧ 0 < μ ∧ μ < 1 ∧
      ∀ F, Adm F → InRange θd σ F → 0 < F.θ → FlowData γ u δ μ K L F := by
  obtain ⟨δ₁, hδ₁, K, H₁⟩ := graph σ hσ
  obtain ⟨δ₂, hδ₂, L, hL0, H₂⟩ := lipschitz σ hσ
  obtain ⟨δ₃, hδ₃, μ, hμ0, hμ1, H₃⟩ := ellipticity σ hσ
  obtain ⟨δ₄, hδ₄, H₄⟩ := regularity σ hσ
  obtain ⟨δ₅, hδ₅, H₅⟩ := weak σ hσ
  obtain ⟨δ₆, hδ₆, H₆⟩ := trace σ hσ
  have hδ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ ∧ δ ≤ δ₆ := by
    have hm : ∀ {a b : ℝ}, 0 < a → 0 < b → ∃ c > 0, c ≤ a ∧ c ≤ b := fun {a b} ha hb =>
      ⟨min a b, lt_min ha hb, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨a, ha, a1, a2⟩ := hm hδ₁ hδ₂
    obtain ⟨b, hb, b1, b2⟩ := hm hδ₃ hδ₄
    obtain ⟨c, hc, c1, c2⟩ := hm hδ₅ hδ₆
    obtain ⟨d, hd, d1, d2⟩ := hm ha hb
    obtain ⟨δ, hδ, e1, e2⟩ := hm hd hc
    exact ⟨δ, hδ, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5, d6⟩ := hδ
  refine ⟨δ, μ, K, ⟨L, hL0⟩, hδ, hμ0, hμ1, fun F ha hr h0 => ?_⟩
  obtain ⟨g1, g2, g3⟩ := H₁ F ha hr
  exact
    { angle_pos := h0
      angle_lt := hr.2.1
      foot_pos := hr.2.2
      graph := fun T a b => g1 T a (b.trans_le d1)
      foot_val := g2
      lipf := g3.mono (Ico_subset_Ico_right d1)
      lip := fun a ha' haδ b hb hbδ =>
        H₂ F ha hr a ha' (haδ.trans_le d2) b hb (hbδ.trans_le d2)
      ell := fun a ha' haδ => H₃ F ha hr a ha' (haδ.trans_le d3)
      reg := fun a ha' haδ => H₄ F ha hr a ha' (haδ.trans_le d4)
      weak := fun η a b c => H₅ F ha hr η a b (c.trans (Metric.ball_subset_ball d5))
      trace := fun a ha' haδ => H₆ F ha hr a ha' (haδ.trans_le d6) }

/-- **`BlowUpCompactness` is a theorem**: Step 1 of the proof and the choice of a boundary piece in
Step 2, from the cited inputs and the interior estimate. -/
theorem blowUpCompactness_of_inputs {θd : ℝ} (hγ : 1 < γ) (Adm : Flow → Prop)
    (graph : GraphStructure Adm θd)
    (lipschitz : LipschitzBound Adm θd)
    (ellipticity : UniformEllipticity γ u Adm θd)
    (regularity : InteriorRegularity Adm θd)
    (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot γ u Adm)
    (weak : WeakEquation γ u Adm θd)
    (trace : ShockTrace u Adm θd)
    (estimate : InteriorEstimate) : BlowUpCompactness γ u Adm θd := by
  intro s θ hs hd h0 h1 hθ hfoot i x q hi hx hx0 hq
  have hσ : 0 < (θ - θd) / 2 := by linarith
  obtain ⟨δ, μ, K, L, hδ, hμ0, hμ1, H⟩ := exists_flowData hσ Adm graph lipschitz ellipticity
    regularity weak trace
  have hdata : ∀ᶠ j in atTop, FlowData γ u δ μ K L (s j) := by
    filter_upwards [hθ.eventually (lt_mem_nhds (by linarith : θd + (θ - θd) / 2 < θ)),
      hθ.eventually (lt_mem_nhds h0)] with j hj hj0
    exact H _ (hs j).1 ⟨hj.le, (hs j).2.1, (hs j).2.2⟩ hj0
  have hA : Approach γ u θ δ L μ s :=
    { foot_pos := fun j => (hs j).2.2
      angle_lt := fun j => (hs j).2.1
      angle := hθ
      foot := hfoot
      graph := hdata.mono fun j h => h.graph
      lip := hdata.mono fun j h => h.lip
      elliptic := hdata.mono fun j h => h.ell
      regular := hdata.mono fun j h a ha hb => (h.reg a ha hb).1
      vertex := fun j => vertex _ (hs j).1 (hs j).2.2
      normal := fun j => normal _ (hs j).1 (hs j).2.2 }
  have hz : Tendsto (fun n => (i n, x n)) atTop (vertexFilter s) :=
    tendsto_vertexFilter.2 ⟨hi, hx0, Eventually.of_forall hx⟩
  have hφ : Tendsto (fun n => (s (i n)).φ (x n)) atTop (𝓝 0) := (hA.phi_tendsto hδ h0).comp hz
  have hfin : HasBlowUp γ u θ (fun n => s (i n)) x q :=
    hasBlowUp hγ estimate hδ hμ0 hμ1 h0 h1 (hi.eventually hdata) (hθ.comp hi) hx hx0 hφ hq
  exact hfin

/-- **Theorem 1 from cited inputs only.** `θ_c ≤ max(θ_d, θ_s)`, and admissible solutions with
`P₂ ≠ P₃` exist for every wedge angle in `(max(θ_d, θ_s), π/2)`. Every hypothesis stands for a
statement of [B], a short derivation from one (see the docstrings in `Inputs.lean`), or a textbook
theorem; `hθc` is [B] Lemma 15.7.4 (i). `BlowUpCompactness` is proved. -/
theorem main_of_cited {γ u θd θc : ℝ} (hγ : 1 < γ) (hu : 1 < u) (Adm : Flow → Prop)
    (hθc : θc < Real.pi / 2)
    (attachment : AttachmentAtCriticalAngle Adm θd θc)
    (foot : FootTendsToVertex Adm θd)
    (existence : ExistenceAboveCriticalAngle Adm θc)
    (graph : GraphStructure Adm θd)
    (lipschitz : LipschitzBound Adm θd)
    (ellipticity : UniformEllipticity γ u Adm θd)
    (regularity : InteriorRegularity Adm θd)
    (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot γ u Adm)
    (weak : WeakEquation γ u Adm θd)
    (trace : ShockTrace u Adm θd)
    (estimate : InteriorEstimate)
    (quasiregular : QuasiregularConstOrOpen) :
    θc ≤ max θd (thetaS γ u) ∧
      ∀ θ, max θd (thetaS γ u) < θ → θ < Real.pi / 2 → ∃ F, Adm F ∧ F.θ = θ ∧ 0 < F.foot :=
  main_of_inputs hγ hu Adm hθc attachment foot existence graph lipschitz ellipticity regularity
    vertex normal
    (blowUpCompactness_of_inputs hγ Adm graph lipschitz ellipticity regularity vertex normal weak
      trace estimate)
    quasiregular

end WedgeShock
