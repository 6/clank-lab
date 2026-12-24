import WedgeShock.Inputs
import WedgeShock.Topology
import WedgeShock.Bridge

/-! # Part E: Theorem 1 from the named inputs -/

open Set Filter Topology Complex

namespace WedgeShock

variable {γ u : ℝ}

/-! ### The smaller disc -/

theorem soundSq_anti (hγ : 1 < γ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    soundSq γ u t ≤ soundSq γ u s := by
  unfold soundSq
  have : s ^ 2 ≤ t ^ 2 := by gcongr
  nlinarith

/-- The bound `|q| ≤ (1 - μ) c(q)` describes a closed disc of subsonic radius. -/
theorem exists_radius (hγ : 1 < γ) (hu : 1 < u) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    ∃ r, 0 ≤ r ∧ Subsonic γ u r ∧
      ∀ s, 0 ≤ s → s ^ 2 ≤ (1 - μ) ^ 2 * soundSq γ u s → s ≤ r := by
  have hg : 0 < (γ - 1) / 2 := by linarith
  have hk0 : 0 < (1 - μ) ^ 2 := by have : 0 < 1 - μ := by linarith
                                   positivity
  have hk1 : (1 - μ) ^ 2 < 1 := by nlinarith
  set k := (1 - μ) ^ 2
  set g := (γ - 1) / 2
  have hC : 0 < 1 + g * u ^ 2 := by positivity
  have hD : 0 < 1 + k * g := by positivity
  set r := √(k * (1 + g * u ^ 2) / (1 + k * g))
  have hr2 : r ^ 2 = k * (1 + g * u ^ 2) / (1 + k * g) := Real.sq_sqrt (by positivity)
  have hr2' : r ^ 2 * (1 + k * g) = k * (1 + g * u ^ 2) := by rw [hr2]; field_simp
  have hS : soundSq γ u r = 1 + g * (u ^ 2 - r ^ 2) := rfl
  have he : r ^ 2 = k * soundSq γ u r := by rw [hS]; linarith
  have hSpos : 0 < soundSq γ u r := by
    have h2 : 0 < k * soundSq γ u r := by rw [← he, hr2]; positivity
    exact (pos_iff_pos_of_mul_pos h2).1 hk0
  refine ⟨r, Real.sqrt_nonneg _, ?_, fun s hs h => ?_⟩
  · unfold Subsonic
    calc r ^ 2 = k * soundSq γ u r := he
      _ < 1 * soundSq γ u r := by gcongr
      _ = _ := one_mul _
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hD]
    have : soundSq γ u s = 1 + g * (u ^ 2 - s ^ 2) := rfl
    rw [this] at h
    linarith

/-! ### Step 2 -/

theorem coef_form (p : ℂ) (s t : ℝ) :
    (soundSq γ u ‖p‖ - ‖p‖ ^ 2) * (s ^ 2 + t ^ 2) ≤
      coef γ u p 0 0 * s ^ 2 + 2 * coef γ u p 0 1 * s * t + coef γ u p 1 1 * t ^ 2 := by
  have hns : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  simp only [coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show (soundSq γ u ‖p‖ - ‖p‖ ^ 2) * (s ^ 2 + t ^ 2) =
    soundSq γ u ‖p‖ * (s ^ 2 + t ^ 2) - (p.re ^ 2 + p.im ^ 2) * (s ^ 2 + t ^ 2) by rw [← hns]; ring]
  nlinarith [sq_nonneg (p.re * t - p.im * s)]

theorem coef_posDef {p : ℂ} (hp : Subsonic γ u ‖p‖) : (coef γ u p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coef]
  · intro x hx
    have h := coef_form (γ := γ) (u := u) p (x 0) (x 1)
    have hx2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra h'
      push Not at h'
      apply hx
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i; fin_cases i <;> simp [h0, h1]
    have h2 : 0 < (soundSq γ u ‖p‖ - ‖p‖ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) :=
      mul_pos (sub_pos.2 hp) hx2
    have h3 : coef γ u p 1 0 = coef γ u p 0 1 := by simp [coef]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, h3]
    linarith

/-- **Step 2.** If the gradients of a blow-up limit stay in a set `E` inside the disc of radius
`r`, and the gradient at `0` is not interior to `E`, then it lies in `A ∪ V`. -/
theorem mem_of_not_interior (hγ : 1 < γ) (hu : 1 < u) (hqr : QuasiregularConstOrOpen) {θ r : ℝ}
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hr : Subsonic γ u r) {E : Set ℂ}
    (hEr : ∀ p ∈ E, ‖p‖ ≤ r) {G : Set ℂ} {ψ : ℂ → ℝ} (hb : IsBlowUp γ u θ G ψ)
    (hE : ∀ y ∈ G, grad ψ y ∈ E) (hq : grad ψ 0 ∉ interior E) :
    grad ψ 0 ∈ polarA γ u ∪ linesV θ := by
  have hsub : ∀ y ∈ G, Subsonic γ u ‖grad ψ y‖ := fun y hy =>
    hr.mono hγ (norm_nonneg _) (hEr _ (hE y hy))
  have hgc : ∀ y, grad ψ y = (starRingEnd ℂ) (cgrad ψ y) := fun y => by simp [cgrad]
  have hm0 : 0 < soundSq γ u r - r ^ 2 := sub_pos.2 hr
  have hconst : ∀ y ∈ G, grad ψ y = grad ψ 0 := by
    rcases hqr G (cgrad ψ) (2 * soundSq γ u 0 / (soundSq γ u r - r ^ 2)) hb.isOpen hb.isConnected
      (contDiffOn_cgrad hb.isOpen hb.contDiff) (fun x hx =>
        cgrad_quasiregular hb.isOpen hb.contDiff (a := fun y => coef γ u (grad ψ y))
          (fun y hy => coef_posDef (hsub y hy)) hm0
          (fun y hy s t => by
            refine le_trans ?_ (coef_form _ s t)
            have e1 := soundSq_anti (u := u) hγ (norm_nonneg _) (hEr _ (hE y hy))
            have e2 : ‖grad ψ y‖ ^ 2 ≤ r ^ 2 := by gcongr; exact hEr _ (hE y hy)
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (fun y hy => by
            have e1 := soundSq_anti (u := u) hγ le_rfl (norm_nonneg (grad ψ y))
            simp only [coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith [sq_nonneg (grad ψ y).re, sq_nonneg (grad ψ y).im])
          hb.equation hx) with ⟨c, hc⟩ | hopen
    · intro y hy
      rw [hgc, hgc, hc y hy, hc 0 hb.zero_mem]
    · exfalso
      apply hq
      have ho := hopen G Subset.rfl hb.isOpen
      refine mem_interior.2 ⟨(starRingEnd ℂ) ⁻¹' (cgrad ψ '' G), ?_, ho.preimage continuous_conj,
        ⟨0, hb.zero_mem, rfl⟩⟩
      rintro p ⟨y, hy, hyp⟩
      have : p = grad ψ y := by rw [hgc, hyp, Complex.conj_conj]
      rw [this]
      exact hE y hy
  rcases hb.piece with h | h
  · exact Or.inr (mem_linesV_of_wedgePiece h0 h1 (hsub 0 hb.zero_mem) hconst h)
  · exact Or.inl (mem_polarA_of_shockPiece hγ hu hb.isOpen hb.isConnected hb.contDiff
      (hsub 0 hb.zero_mem) hconst h)

/-! ### The limit set -/

/-- The filter "`i → ∞`, `x → P₃`, `x` in the `i`-th region". -/
noncomputable def vertexFilter (s : ℕ → Flow) : Filter (ℕ × ℂ) :=
  (atTop ×ˢ 𝓝 0) ⊓ 𝓟 {z | z.2 ∈ region (s z.1)}

/-- The gradient at the point `z.2` of the flow number `z.1`. -/
noncomputable def gradAt (s : ℕ → Flow) (z : ℕ × ℂ) : ℂ := grad (s z.1).φ z.2

/-- The limit set `E` of the proof. -/
def limitSet (s : ℕ → Flow) : Set ℂ := {q | MapClusterPt q (vertexFilter s) (gradAt s)}

theorem isClosed_limitSet (s : ℕ → Flow) : IsClosed (limitSet s) := isClosed_setOfPred_clusterPt

theorem tendsto_vertexFilter {s : ℕ → Flow} {ι : Type*} {l : Filter ι} {z : ι → ℕ × ℂ} :
    Tendsto z l (vertexFilter s) ↔ Tendsto (fun n => (z n).1) l atTop ∧
      Tendsto (fun n => (z n).2) l (𝓝 0) ∧ ∀ᶠ n in l, (z n).2 ∈ region (s (z n).1) := by
  rw [vertexFilter, tendsto_inf, tendsto_principal, Filter.tendsto_prod_iff', and_assoc]
  rfl

/-- `E` is the set of sequential limits of gradients, as in the proof. -/
theorem mem_limitSet_iff {s : ℕ → Flow} {q : ℂ} : q ∈ limitSet s ↔
    ∃ (i : ℕ → ℕ) (x : ℕ → ℂ), Tendsto i atTop atTop ∧ (∀ n, x n ∈ region (s (i n))) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto (fun n => grad (s (i n)).φ (x n)) atTop (𝓝 q) := by
  constructor
  · intro h
    have hne : (vertexFilter s ⊓ comap (gradAt s) (𝓝 q)).NeBot := by
      rw [neBot_inf_comap_iff_map, inf_comm]
      exact h
    have : (vertexFilter s).IsCountablyGenerated := by unfold vertexFilter; infer_instance
    obtain ⟨z, hz⟩ := exists_seq_tendsto (vertexFilter s ⊓ comap (gradAt s) (𝓝 q))
    obtain ⟨hz1, hz2⟩ := tendsto_inf.1 hz
    obtain ⟨a1, a2, a3⟩ := tendsto_vertexFilter.1 hz1
    obtain ⟨N, hN⟩ := eventually_atTop.1 a3
    have hsh := tendsto_add_atTop_nat N
    exact ⟨fun n => (z (n + N)).1, fun n => (z (n + N)).2, a1.comp hsh,
      fun n => hN _ (Nat.le_add_left _ _), a2.comp hsh, (tendsto_comap_iff.1 hz2).comp hsh⟩
  · rintro ⟨i, x, hi, hx, hx0, hq⟩
    have hz : Tendsto (fun n => (i n, x n)) atTop (vertexFilter s) :=
      tendsto_vertexFilter.2 ⟨hi, hx0, Eventually.of_forall hx⟩
    exact MapClusterPt.of_comp hz hq.mapClusterPt

theorem eventually_vertexFilter {s : ℕ → Flow} {p : ℕ × ℂ → Prop}
    (h : ∀ᶠ z in vertexFilter s, p z) :
    ∃ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ region (s i), ‖x‖ < ε → p (i, x) := by
  rw [vertexFilter, eventually_inf_principal, eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, hab⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  exact ⟨ε, hε, ha.mono fun i hi x hx hxε => hab hi (hball (by simpa using hxε)) hx⟩

theorem vertexFilter_eventually {s : ℕ → Flow} {p : ℕ × ℂ → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ i in atTop, ∀ x ∈ region (s i), ‖x‖ < ε → p (i, x)) : ∀ᶠ z in vertexFilter s, p z := by
  rw [vertexFilter, eventually_inf_principal, eventually_prod_iff]
  exact ⟨_, h, fun x => ‖x‖ < ε, by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with x hx using by simpa using hx, fun {i} hi {x} hx hr => hi x hr hx⟩

/-! ### The contradiction -/

/-- Uniform data for one sequence of flows approaching attachment at angle `θ`. -/
structure Approach (γ u θ δ L μ : ℝ) (s : ℕ → Flow) : Prop where
  foot_pos : ∀ i, 0 < (s i).foot
  angle_lt : ∀ i, (s i).θ < Real.pi / 2
  angle : Tendsto (fun i => (s i).θ) atTop (𝓝 θ)
  foot : Tendsto (fun i => (s i).foot) atTop (𝓝 0)
  graph : ∀ᶠ i in atTop, GraphAt δ (s i)
  lip : ∀ᶠ i in atTop, ∀ x ∈ closure (region (s i)), ‖x‖ < δ →
    ∀ y ∈ closure (region (s i)), ‖y‖ < δ → |(s i).φ x - (s i).φ y| ≤ L * ‖x - y‖
  elliptic : ∀ᶠ i in atTop, ∀ x ∈ region (s i), ‖x‖ < δ →
    0 ≤ pseudoSoundSq γ u ‖grad (s i).φ x‖ ((s i).φ x) ∧
    ‖grad (s i).φ x‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖grad (s i).φ x‖ ((s i).φ x)
  regular : ∀ᶠ i in atTop, ∀ x ∈ region (s i), ‖x‖ < δ → ContDiffAt ℝ 2 (s i).φ x
  vertex : ∀ i, Tendsto (grad (s i).φ) (𝓝[region (s i)] 0) (𝓝 0)
  normal : ∀ i, (s i).φ (footPt (s i)) = -(u * (s i).foot) - (s i).foot ^ 2 / 2 ∧
    ∃ p : ℂ, Tendsto (grad (s i).φ) (𝓝[region (s i)] (footPt (s i))) (𝓝 p) ∧ p.im = 0 ∧
      pseudoDens γ u ‖p‖ ((s i).φ (footPt (s i))) * p.re = u + (s i).foot

section
variable {θ δ L μ : ℝ} {s : ℕ → Flow}

theorem Approach.angle_pos (h : Approach γ u θ δ L μ s) (h0 : 0 < θ) :
    ∀ᶠ i in atTop, 0 < (s i).θ := h.angle.eventually (lt_mem_nhds h0)

theorem norm_footPt {F : Flow} (h : 0 < F.foot) : ‖footPt F‖ = F.foot := by
  rw [footPt, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h]

theorem Approach.phi_foot (h : Approach γ u θ δ L μ s) :
    Tendsto (fun i => (s i).φ (footPt (s i))) atTop (𝓝 0) := by
  have : Tendsto (fun i => -(u * (s i).foot) - (s i).foot ^ 2 / 2) atTop
      (𝓝 (-(u * 0) - 0 ^ 2 / 2)) :=
    ((h.foot.const_mul u).neg).sub ((h.foot.pow 2).div_const 2)
  simp only [mul_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at this
  exact this.congr fun i => (h.normal i).1.symm

/-- The potential tends to `φ₁(P₃)` at the vertex. -/
theorem Approach.phi_tendsto (h : Approach γ u θ δ L μ s) (hδ : 0 < δ) (h0 : 0 < θ) :
    Tendsto (fun z : ℕ × ℂ => (s z.1).φ z.2) (vertexFilter s) (𝓝 0) := by
  have hfst : Tendsto (fun z : ℕ × ℂ => z.1) (vertexFilter s) atTop :=
    (tendsto_vertexFilter.1 tendsto_id).1
  have hsnd : Tendsto (fun z : ℕ × ℂ => z.2) (vertexFilter s) (𝓝 0) :=
    (tendsto_vertexFilter.1 tendsto_id).2.1
  have hmem : ∀ᶠ z : ℕ × ℂ in vertexFilter s, z.2 ∈ region (s z.1) :=
    (tendsto_vertexFilter.1 tendsto_id).2.2
  have hb : Tendsto (fun z : ℕ × ℂ => L * (‖z.2‖ + (s z.1).foot) + |(s z.1).φ (footPt (s z.1))|)
      (vertexFilter s) (𝓝 0) := by
    have := ((hsnd.norm.add (h.foot.comp hfst)).const_mul L).add ((h.phi_foot.comp hfst).abs)
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hmem, hfst.eventually h.lip, hfst.eventually h.graph,
    hfst.eventually (h.angle_pos h0), hsnd.eventually (Metric.ball_mem_nhds 0 hδ),
    hfst.eventually (h.foot.eventually (gt_mem_nhds hδ))] with z a1 a2 a3 a4 a5 a6
  have hcl : footPt (s z.1) ∈ closure (region (s z.1)) :=
    closure_mono (axisSeg_subset_region a3 a4 (h.angle_lt _) hδ) (closure_axisSeg (h.foot_pos _)).2
  have a5' : ‖z.2‖ < δ := by simpa using a5
  have hL : |(s z.1).φ z.2 - (s z.1).φ (footPt (s z.1))| ≤ L * ‖z.2 - footPt (s z.1)‖ :=
    a2 _ (subset_closure a1) a5' _ hcl (by rwa [norm_footPt (h.foot_pos _)])
  have hL0 : 0 ≤ L ∨ ‖z.2 - footPt (s z.1)‖ = 0 := by
    rcases (norm_nonneg (z.2 - footPt (s z.1))).eq_or_lt with e | e
    · exact Or.inr e.symm
    · left
      by_contra hneg
      push Not at hneg
      have := (abs_nonneg _).trans hL
      nlinarith
  have hn : ‖z.2 - footPt (s z.1)‖ ≤ ‖z.2‖ + (s z.1).foot := by
    rw [← norm_footPt (h.foot_pos z.1)]; exact norm_sub_le _ _
  have hL2 : L * ‖z.2 - footPt (s z.1)‖ ≤ L * (‖z.2‖ + (s z.1).foot) := by
    rcases hL0 with e | e
    · gcongr
    · rcases le_or_gt 0 L with e' | e'
      · gcongr
      · exfalso
        have hz : z.2 = footPt (s z.1) := sub_eq_zero.1 (norm_eq_zero.1 e)
        have hS : coordS (s z.1).θ (footPt (s z.1)) = (s z.1).foot * Real.sin (s z.1).θ := by
          simp [coordS, footPt]
        have hT : coordT (s z.1).θ (footPt (s z.1)) = -((s z.1).foot * Real.cos (s z.1).θ) := by
          simp [coordT, footPt]
        rw [hz] at a1
        have := a1.2.1
        rw [hT] at this
        exact lt_irrefl _ this
  rw [Real.norm_eq_abs]
  have := abs_add_le ((s z.1).φ z.2 - (s z.1).φ (footPt (s z.1))) ((s z.1).φ (footPt (s z.1)))
  rw [sub_add_cancel] at this
  linarith

/-- Once `|φ| ≤ 1` the ellipticity bound also bounds the gradient. -/
theorem grad_bound (hγ : 1 < γ) {k t z : ℝ} (hk : k ≤ 1) (hz : |z| ≤ 1)
    (hp : 0 ≤ pseudoSoundSq γ u t z) (h : t ^ 2 ≤ k * pseudoSoundSq γ u t z) :
    t ≤ 1 + (γ - 1) / 2 * u ^ 2 + (γ - 1) := by
  have h1 : t ^ 2 ≤ pseudoSoundSq γ u t z := h.trans (mul_le_of_le_one_left hp hk)
  unfold pseudoSoundSq soundSq at h1
  have hz' := (abs_le.1 hz).1
  have hB : t ^ 2 ≤ 1 + (γ - 1) / 2 * u ^ 2 + (γ - 1) := by
    nlinarith [sq_nonneg t, mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 1) (sq_nonneg t)]
  have hB1 : 1 ≤ 1 + (γ - 1) / 2 * u ^ 2 + (γ - 1) := by nlinarith [sq_nonneg u]
  nlinarith

theorem mu_sq_le {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : (1 - μ) ^ 2 ≤ 1 := by nlinarith

theorem continuous_soundSq_norm : Continuous fun q : ℂ => soundSq γ u ‖q‖ := by
  unfold soundSq; fun_prop

/-- The limit of the ellipticity bound. -/
theorem limit_bound {q : ℂ} {p : ℕ → ℂ} {z : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 q))
    (hz : Tendsto z atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ‖p n‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖p n‖ (z n)) :
    ‖q‖ ^ 2 ≤ (1 - μ) ^ 2 * soundSq γ u ‖q‖ := by
  have h1 : Tendsto (fun n => (1 - μ) ^ 2 * pseudoSoundSq γ u ‖p n‖ (z n)) atTop
      (𝓝 ((1 - μ) ^ 2 * (soundSq γ u ‖q‖ - (γ - 1) * 0))) :=
    (((continuous_soundSq_norm.tendsto q).comp hp).sub (hz.const_mul _)).const_mul _
  rw [mul_zero, sub_zero] at h1
  exact le_of_tendsto_of_tendsto (hp.norm.pow 2) h1 h

/-- `E` lies in a closed disc of subsonic velocities, of the radius `r` given by the ellipticity bound. -/
theorem Approach.limitSet_le (h : Approach γ u θ δ L μ s) (hδ : 0 < δ) (h0 : 0 < θ) {r : ℝ}
    (hrad : ∀ t, 0 ≤ t → t ^ 2 ≤ (1 - μ) ^ 2 * soundSq γ u t → t ≤ r) : ∀ q ∈ limitSet s, ‖q‖ ≤ r := by
  intro q hq
  have hell : ∀ᶠ z in vertexFilter s, 0 ≤ pseudoSoundSq γ u ‖gradAt s z‖ ((s z.1).φ z.2) ∧
      ‖gradAt s z‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖gradAt s z‖ ((s z.1).φ z.2) :=
    vertexFilter_eventually hδ h.elliptic
  obtain ⟨i, x, hi, hx, hx0, hlim⟩ := mem_limitSet_iff.1 hq
  have hz : Tendsto (fun n => (i n, x n)) atTop (vertexFilter s) :=
    tendsto_vertexFilter.2 ⟨hi, hx0, Eventually.of_forall hx⟩
  exact hrad _ (norm_nonneg _)
    (limit_bound hlim ((h.phi_tendsto hδ h0).comp hz) ((hz.eventually hell).mono fun n hn => hn.2))

/-- **Lemma 4 (Step 2).** `∂E ⊂ A ∪ V`, for every angle `θ` in `(0, π/2)` and every sequence with blow-up limits at
the vertex whose set `E` of limits lies in the closed disc of radius `r`, where the speeds are subsonic. -/
theorem frontier_limitSet_subset (hγ : 1 < γ) (hu : 1 < u) (hqr : QuasiregularConstOrOpen)
    (h0 : 0 < θ) (h2 : θ < Real.pi / 2) {r : ℝ} (hr : Subsonic γ u r) (hEr : ∀ q ∈ limitSet s, ‖q‖ ≤ r)
    (hblow : ∀ (i : ℕ → ℕ) (x : ℕ → ℂ) (q : ℂ), Tendsto i atTop atTop →
      (∀ n, x n ∈ region (s (i n))) → Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => grad (s (i n)).φ (x n)) atTop (𝓝 q) →
      ∃ (G : Set ℂ) (ψ : ℂ → ℝ), IsBlowUp γ u θ G ψ ∧ grad ψ 0 = q ∧
        ∃ (k : ℕ → ℕ) (R : ℕ → ℝ), StrictMono k ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
          ∀ y ∈ G, (∀ᶠ n in atTop, x (k n) + R n * y ∈ region (s (i (k n)))) ∧
            Tendsto (fun n => grad (s (i (k n))).φ (x (k n) + R n * y)) atTop
              (𝓝 (grad ψ y))) :
    frontier (limitSet s) ⊆ setK γ u θ r := by
  intro q hq
  have hqE : q ∈ limitSet s := (isClosed_limitSet s).frontier_subset hq
  refine ⟨?_, mem_closedBall_zero_iff.2 (hEr q hqE)⟩
  obtain ⟨i, x, hi, hx, hx0, hlim⟩ := mem_limitSet_iff.1 hqE
  obtain ⟨G, ψ, hbu, rfl, k, R, hk, -, hR, hconv⟩ := hblow i x q hi hx hx0 hlim
  refine mem_of_not_interior hγ hu hqr h0 h2 hr hEr hbu (fun y hy => ?_) hq.2
  obtain ⟨c1, c2⟩ := hconv y hy
  have hz : Tendsto (fun n => (i (k n), x (k n) + R n * y)) atTop (vertexFilter s) := by
    refine tendsto_vertexFilter.2 ⟨hi.comp hk.tendsto_atTop, ?_, c1⟩
    have hRc : Tendsto (fun n => (R n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp hR
    have := (hx0.comp hk.tendsto_atTop).add (hRc.mul_const y)
    simpa using this
  exact MapClusterPt.of_comp hz c2.mapClusterPt

/-- **Lemma 5 (Step 3).** For `θ_s < θ < π/2` a bounded set `E` with `∂E ⊂ A ∪ V` lies in `A ∪ V`. (`A ∩ V = ∅` is
`disjoint_polarA_linesV`.) -/
theorem limitSet_subset (hγ : 1 < γ) (hu : 1 < u) (h1 : thetaS γ u < θ) (h2 : θ < Real.pi / 2) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : Subsonic γ u r) (hEr : ∀ q ∈ limitSet s, ‖q‖ ≤ r)
    (hfr : frontier (limitSet s) ⊆ setK γ u θ r) : limitSet s ⊆ setK γ u θ r :=
  subset_of_frontier_subset
    ((isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_limitSet s)
      fun q hq => mem_closedBall_zero_iff.2 (hEr q hq))
    (isCompact_setK hγ hu hr) (isConnected_compl_setK hγ hu h1 h2 hr0 hr) hfr

/-- **Theorem 1, the contradiction.** No sequence of flows with uniform estimates approaches
attachment at an angle `θ` in `(θ_s, π/2)`. Steps 2, 3 and 4 of the proof. -/
theorem no_attachment (hγ : 1 < γ) (hu : 1 < u) (hqr : QuasiregularConstOrOpen)
    (h1 : thetaS γ u < θ) (h2 : θ < Real.pi / 2) (hδ : 0 < δ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (h : Approach γ u θ δ L μ s)
    (hblow : ∀ (i : ℕ → ℕ) (x : ℕ → ℂ) (q : ℂ), Tendsto i atTop atTop →
      (∀ n, x n ∈ region (s (i n))) → Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => grad (s (i n)).φ (x n)) atTop (𝓝 q) →
      ∃ (G : Set ℂ) (ψ : ℂ → ℝ), IsBlowUp γ u θ G ψ ∧ grad ψ 0 = q ∧
        ∃ (k : ℕ → ℕ) (R : ℕ → ℝ), StrictMono k ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
          ∀ y ∈ G, (∀ᶠ n in atTop, x (k n) + R n * y ∈ region (s (i (k n)))) ∧
            Tendsto (fun n => grad (s (i (k n))).φ (x (k n) + R n * y)) atTop
              (𝓝 (grad ψ y))) : False := by
  have h0 : 0 < θ := lt_of_le_of_lt thetaS_nonneg h1
  obtain ⟨r, hr0, hr, hrad⟩ := exists_radius hγ hu hμ0 hμ1
  have hphi := h.phi_tendsto hδ h0
  have hell : ∀ᶠ z in vertexFilter s, 0 ≤ pseudoSoundSq γ u ‖gradAt s z‖ ((s z.1).φ z.2) ∧
      ‖gradAt s z‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖gradAt s z‖ ((s z.1).φ z.2) :=
    vertexFilter_eventually hδ h.elliptic
  set B := 1 + (γ - 1) / 2 * u ^ 2 + (γ - 1) with hB
  have hbound : ∀ᶠ z in vertexFilter s, ‖gradAt s z‖ ≤ B := by
    filter_upwards [hell, hphi.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with z a1 a2
    exact grad_bound hγ (mu_sq_le hμ0 hμ1) (by simpa using a2) a1.1 a1.2
  have hEr := h.limitSet_le hδ h0 hrad
  have hEK : limitSet s ⊆ setK γ u θ r :=
    limitSet_subset hγ hu h1 h2 hr0 hr hEr (frontier_limitSet_subset hγ hu hqr h0 h2 hr hEr hblow)
  -- Step 4
  set A' := polarA γ u ∩ Metric.closedBall 0 r with hA'
  set V' := linesV θ ∩ Metric.closedBall 0 r with hV'
  have hnear : ∀ U, IsOpen U → A' ∪ V' ⊆ U → ∀ᶠ z in vertexFilter s, gradAt s z ∈ U := by
    intro U hU hKU
    by_contra hcon
    have hfreq : ∃ᶠ z in vertexFilter s, gradAt s z ∈ Metric.closedBall 0 B \ U := by
      refine ((not_eventually.1 hcon).and_eventually hbound).mono fun z hz =>
        ⟨mem_closedBall_zero_iff.2 hz.2, hz.1⟩
    obtain ⟨q, hq, hcl⟩ :=
      ((isCompact_closedBall (0 : ℂ) B).diff hU).exists_mapClusterPt_of_frequently hfreq
    apply hq.2
    apply hKU
    have := hEK hcl
    rwa [setK, union_inter_distrib_right] at this
  -- the open segments `P₂P₃` lie in the regions and shrink to the vertex
  have hseg : ∀ᶠ i in atTop, axisSeg (s i) ⊆ region (s i) := by
    filter_upwards [h.graph, h.angle_pos h0] with i a1 a2
    exact axisSeg_subset_region a1 a2 (h.angle_lt i) hδ
  have hsmall : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ axisSeg (s i), ‖x‖ < ε := by
    intro ε hε
    filter_upwards [h.foot.eventually (gt_mem_nhds hε)] with i a1 x hx
    exact (norm_lt_of_mem_axisSeg hx).trans a1
  have himg : ∀ᶠ i in atTop, IsPreconnected (grad (s i).φ '' axisSeg (s i)) := by
    filter_upwards [hseg, h.regular, hsmall δ hδ] with i a1 a3 a4
    refine (isPreconnected_axisSeg (s i)).image _ ?_
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hf : ContinuousAt (fderiv ℝ (s i).φ) x :=
      ((a3 x (a1 hx) (a4 x hx)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have : grad (s i).φ = fun x => (starRingEnd ℂ) (toC (fderiv ℝ (s i).φ x)) := by
      funext y; rw [toC_apply]; apply Complex.ext <;> simp [grad]
    rw [this]
    exact continuous_conj.continuousAt.comp (toC.continuous.continuousAt.comp hf)
  have hinU : ∀ U, IsOpen U → A' ∪ V' ⊆ U →
      ∀ᶠ i in atTop, grad (s i).φ '' axisSeg (s i) ⊆ U := by
    intro U oU hKU
    obtain ⟨ε, hε, hεU⟩ := eventually_vertexFilter (hnear U oU hKU)
    filter_upwards [hεU, hsmall ε hε, hseg] with i a1 a2 a3
    rintro _ ⟨x, hx, rfl⟩
    exact a1 x (a3 hx) (a2 x hx)
  -- limits of the gradient at the endpoints are in the closure of the image
  have hend : ∀ i (x₀ q : ℂ), axisSeg (s i) ⊆ region (s i) → x₀ ∈ closure (axisSeg (s i)) →
      Tendsto (grad (s i).φ) (𝓝[region (s i)] x₀) (𝓝 q) →
      q ∈ closure (grad (s i).φ '' axisSeg (s i)) := by
    intro i x₀ q a1 a2 a3
    have : (𝓝[axisSeg (s i)] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 a2
    exact mem_closure_of_tendsto (a3.mono_left (nhdsWithin_mono _ a1))
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨x, hx, rfl⟩)
  choose p hp him hflux using fun i => (h.normal i).2
  have hpell : ∀ᶠ i in atTop, 0 ≤ pseudoSoundSq γ u ‖p i‖ ((s i).φ (footPt (s i))) ∧
      ‖p i‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖p i‖ ((s i).φ (footPt (s i))) := by
    filter_upwards [hseg, h.elliptic, hsmall δ hδ, h.lip,
      h.foot.eventually (gt_mem_nhds hδ)] with i a1 a2 a3 a4 a7
    have hne : (𝓝[axisSeg (s i)] (footPt (s i))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (closure_axisSeg (h.foot_pos i)).2
    have hle : 𝓝[axisSeg (s i)] (footPt (s i)) ≤ 𝓝[region (s i)] (footPt (s i)) :=
      nhdsWithin_mono _ a1
    have hcl : footPt (s i) ∈ closure (region (s i)) :=
      closure_mono a1 (closure_axisSeg (h.foot_pos i)).2
    have hφ : Tendsto (s i).φ (𝓝[axisSeg (s i)] (footPt (s i))) (𝓝 ((s i).φ (footPt (s i)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hz : Tendsto (fun x => L * ‖x - footPt (s i)‖) (𝓝[axisSeg (s i)] (footPt (s i)))
          (𝓝 0) := by
        have : Continuous fun x => L * ‖x - footPt (s i)‖ := by fun_prop
        simpa using (this.tendsto (footPt (s i))).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact a4 x (subset_closure (a1 hx)) (a3 x hx) _ hcl
        (by rwa [norm_footPt (h.foot_pos i)])
    have hg := (hp i).mono_left hle
    have hps : Tendsto (fun x => pseudoSoundSq γ u ‖grad (s i).φ x‖ ((s i).φ x))
        (𝓝[axisSeg (s i)] (footPt (s i)))
        (𝓝 (pseudoSoundSq γ u ‖p i‖ ((s i).φ (footPt (s i))))) :=
      ((continuous_soundSq_norm.tendsto _).comp hg).sub (hφ.const_mul _)
    have hev : ∀ᶠ x in 𝓝[axisSeg (s i)] (footPt (s i)), x ∈ region (s i) ∧ ‖x‖ < δ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨a1 hx, a3 x hx⟩
    exact ⟨ge_of_tendsto hps (hev.mono fun x hx => (a2 x hx.1 hx.2).1),
      le_of_tendsto_of_tendsto (hg.norm.pow 2) (hps.const_mul _)
        (hev.mono fun x hx => (a2 x hx.1 hx.2).2)⟩
  -- the endpoint values at `P₂` tend to `A'`; in particular `A'` is not empty
  have hpA : ∀ UA, IsOpen UA → A' ⊆ UA → ∀ᶠ i in atTop, p i ∈ UA := by
    intro UA oA sA
    by_contra hcon
    have hfreq : ∃ᶠ i in atTop, p i ∈ Metric.closedBall 0 B \ UA := by
      refine ((not_eventually.1 hcon).and_eventually (hpell.and
        (h.phi_foot.eventually (Metric.closedBall_mem_nhds 0 one_pos)))).mono ?_
      rintro i ⟨b1, b2, b3⟩
      exact ⟨mem_closedBall_zero_iff.2
        (grad_bound hγ (mu_sq_le hμ0 hμ1) (by simpa using b3) b2.1 b2.2), b1⟩
    obtain ⟨q, hq, k, hk, hkq⟩ :=
      ((isCompact_closedBall (0 : ℂ) B).diff oA).tendsto_subseq' hfreq
    apply hq.2
    have hk' := hk.tendsto_atTop
    have hz := h.phi_foot.comp hk'
    have hqr' : ‖q‖ ≤ r := hrad _ (norm_nonneg _)
      (limit_bound hkq hz ((hk'.eventually hpell).mono fun n hn => hn.2))
    have hqs : Subsonic γ u ‖q‖ := hr.mono hγ (norm_nonneg _) hqr'
    have hqim : q.im = 0 := by
      have : Tendsto (fun n => (p (k n)).im) atTop (𝓝 q.im) :=
        (continuous_im.tendsto q).comp hkq
      simp only [him] at this
      exact (tendsto_nhds_unique this tendsto_const_nhds)
    have hqflux : dens γ u ‖q‖ * q.re = u := by
      have e1 : Tendsto (fun n => pseudoSoundSq γ u ‖p (k n)‖ ((s (k n)).φ (footPt (s (k n)))))
          atTop (𝓝 (soundSq γ u ‖q‖ - (γ - 1) * 0)) :=
        ((continuous_soundSq_norm.tendsto q).comp hkq).sub (hz.const_mul _)
      rw [mul_zero, sub_zero] at e1
      have e2 := (e1.rpow_const (p := 1 / (γ - 1)) (Or.inl hqs.pos.ne')).mul
        ((continuous_re.tendsto q).comp hkq)
      have e3 : Tendsto (fun n => u + (s (k n)).foot) atTop (𝓝 (u + 0)) :=
        (h.foot.comp hk').const_add u
      rw [add_zero] at e3
      exact tendsto_nhds_unique e2 (e3.congr fun n => (hflux (k n)).symm)
    refine sA ⟨⟨hqs, (isShockState_iff hγ hu hqs).2 ?_⟩, mem_closedBall_zero_iff.2 hqr'⟩
    have hns : ‖q‖ ^ 2 = q.re ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, hqim]; ring
    rw [hns]
    linear_combination (u - q.re) * hqflux
  refine no_connected_bridge_closure (isCompact_polarA_inter hγ hu hr) (isCompact_linesV_inter θ r)
    ((disjoint_polarA_linesV hγ hu h1 h2).mono inter_subset_left inter_subset_left)
    (fun i => grad (s i).φ '' axisSeg (s i)) himg hinU p (fun _ => 0) ?_ ?_ hpA
    fun U _ hVU => Eventually.of_forall fun _ => hVU ⟨by simp [linesV], by simpa using hr0⟩
  · exact hseg.mono fun i a1 => hend i _ _ a1 (closure_axisSeg (h.foot_pos i)).2 (hp i)
  · exact hseg.mono fun i a1 => hend i _ _ a1 (closure_axisSeg (h.foot_pos i)).1 (h.vertex i)

end

/-- The named inputs give the uniform data of `Approach` for a sequence of admissible flows with `θⁱ → θ` in
`(θ_d, π/2)` and `P₂ⁱ → P₃`. -/
theorem exists_approach {γ u θd θ : ℝ} (Adm : Flow → Prop)
    (graph : GraphStructure Adm θd)
    (lipschitz : LipschitzBound Adm θd)
    (ellipticity : UniformEllipticity γ u Adm θd)
    (regularity : InteriorRegularity Adm θd)
    (vertex : VertexIsStagnation Adm)
    (normal : NormalShockAtFoot γ u Adm)
    {s : ℕ → Flow} (hs1 : ∀ i, Adm (s i) ∧ (s i).θ < Real.pi / 2 ∧ 0 < (s i).foot) (hd : θd < θ)
    (hs2 : Tendsto (fun i => (s i).θ) atTop (𝓝 θ)) (hs3 : Tendsto (fun i => (s i).foot) atTop (𝓝 0)) :
    ∃ δ L μ : ℝ, 0 < δ ∧ 0 < μ ∧ μ < 1 ∧ Approach γ u θ δ L μ s := by
  have hσ : 0 < (θ - θd) / 2 := by linarith
  obtain ⟨δ₁, hδ₁, _, H₁⟩ := graph _ hσ
  obtain ⟨δ₂, hδ₂, L₂, _, H₂⟩ := lipschitz _ hσ
  obtain ⟨δ₃, hδ₃, μ, hμ0, hμ1, H₃⟩ := ellipticity _ hσ
  obtain ⟨δ₄, hδ₄, H₄⟩ := regularity _ hσ
  have hrange : ∀ᶠ i in atTop, InRange θd ((θ - θd) / 2) (s i) := by
    filter_upwards [hs2.eventually (lt_mem_nhds (by linarith : θd + (θ - θd) / 2 < θ))]
      with i hi
    exact ⟨hi.le, (hs1 i).2.1, (hs1 i).2.2⟩
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hA : Approach γ u θ δ L₂ μ s :=
    { foot_pos := fun i => (hs1 i).2.2
      angle_lt := fun i => (hs1 i).2.1
      angle := hs2
      foot := hs3
      graph := by
        filter_upwards [hrange] with i a1 T h1 h2
        exact (H₁ _ (hs1 i).1 a1).1 T h1 (h2.trans_le d1)
      lip := by
        filter_upwards [hrange] with i a1 x hx hxδ y hy hyδ
        exact H₂ _ (hs1 i).1 a1 x hx (hxδ.trans_le d2) y hy (hyδ.trans_le d2)
      elliptic := by
        filter_upwards [hrange] with i a1 x hx hxδ
        exact H₃ _ (hs1 i).1 a1 x hx (hxδ.trans_le d3)
      regular := by
        filter_upwards [hrange] with i a1 x hx hxδ
        exact (H₄ _ (hs1 i).1 a1 x hx (hxδ.trans_le d4)).1
      vertex := fun i => vertex _ (hs1 i).1 (hs1 i).2.2
      normal := fun i => normal _ (hs1 i).1 (hs1 i).2.2 }
  exact ⟨δ, L₂, μ, hδ, hμ0, hμ1, hA⟩

/-- **Theorem 1 from the named inputs.** For `γ > 1` and `u = u₁/c₁ > 1`, the critical
angle satisfies `θ_c ≤ max (θ_d, θ_s)`, and for every `θ_w` in `(max (θ_d, θ_s), π/2)` there is an
admissible solution with `P₂ ≠ P₃`. The hypothesis `hθc` is [B] Lemma 15.7.4 (i). -/
theorem main_of_inputs {γ u θd θc : ℝ} (hγ : 1 < γ) (hu : 1 < u) (Adm : Flow → Prop)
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
    (blowup : BlowUpCompactness γ u Adm θd)
    (quasiregular : QuasiregularConstOrOpen) :
    θc ≤ max θd (thetaS γ u) ∧
      ∀ θ, max θd (thetaS γ u) < θ → θ < Real.pi / 2 → ∃ F, Adm F ∧ F.θ = θ ∧ 0 < F.foot := by
  have hle : θc ≤ max θd (thetaS γ u) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hd, hs⟩ := max_lt_iff.1 hcon
    obtain ⟨s, hs1, hs2, hs0⟩ := attachment hd
    have hσ : 0 < (θc - θd) / 2 := by linarith
    have hrange : ∀ᶠ i in atTop, InRange θd ((θc - θd) / 2) (s i) := by
      filter_upwards [hs2.eventually (lt_mem_nhds (by linarith : θd + (θc - θd) / 2 < θc))]
        with i hi
      exact ⟨hi.le, (hs1 i).2.1, (hs1 i).2.2⟩
    have hs3 : Tendsto (fun i => (s i).foot) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη, H⟩ := foot _ hσ ε hε
      filter_upwards [hrange, hs0.eventually (gt_mem_nhds hη)] with i a1 a2
      rw [Real.dist_eq, sub_zero, abs_of_pos (hs1 i).2.2]
      exact H _ (hs1 i).1 a1 a2
    obtain ⟨δ, L, μ, hδ, hμ0, hμ1, hA⟩ := exists_approach Adm graph lipschitz ellipticity regularity vertex normal
      hs1 hd hs2 hs3
    exact no_attachment hγ hu quasiregular hs hθc hδ hμ0 hμ1 hA
      (blowup s θc hs1 hd (thetaS_nonneg.trans_lt hs) hθc hs2 hs3)
  exact ⟨hle, fun θ h1 h2 => existence θ (hle.trans_lt h1) h2⟩

end WedgeShock
