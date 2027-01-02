import Flight.Comparison

/-! # Impulse tail, limiting velocity and the integrated correction -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

variable {r w A a b : ℝ}

lemma integral_inverse_sq (hr : 0 < r) (hw : 0 < w) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, A / (r + t*w)^2) ≤ A / (w * (r + a*w)) := by
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < r + t*w := by
    rw [uIcc_of_le hab] at ht
    have := ha.trans ht.1
    positivity
  have hD (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => -A / w / (r + x*w)) (A / (r + t*w)^2) t := by
    have hd := (hasDerivAt_const t (-A/w)).div
      (((hasDerivAt_id' t).mul_const w).const_add r) (hp t ht).ne'
    convert hd using 1
    field_simp
    ring
  have hg : ContinuousOn (fun t => A / (r+t*w)^2) (uIcc a b) :=
    continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero _ (hp t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hg.intervalIntegrable]
  have hb := ha.trans hab
  rw [neg_div, neg_div, neg_div, sub_neg_eq_add, ← div_div]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

variable [Setting] {M : ℝ} {Y U : ℝ → Space}

structure Escape (M : ℝ) (Y U : ℝ → Space) : Prop extends Reference M Y U (Ici 0) where
  mass : 0 < M
  energy : 4*M ≤ ‖Y 0‖ * ‖U 0‖^2
  cone : ‖Y 0‖ * ‖U 0‖ / 2 ≤ ⟪Y 0,U 0⟫

namespace Escape

lemma rpos (H : Escape M Y U) : 0 < ‖Y 0‖ := norm_pos_iff.mpr (H.free 0 (mem_Ici.mpr le_rfl))

lemma wpos (H : Escape M Y U) : 0 < ‖U 0‖ := by
  by_contra! h
  have he := H.energy
  rw [le_antisymm h (norm_nonneg _)] at he
  linarith [H.mass]

lemma impulse (H : Escape M Y U) (hα : α = 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖U b - U a‖ ≤ 4*M / (‖U 0‖ * (‖Y 0‖ + a * ‖U 0‖)) := by
  have hM := H.mass
  have hr := H.rpos
  have hw := H.wpos
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < ‖Y 0‖ + t * ‖U 0‖ := by
    have := ha.trans ht.1
    positivity
  refine le_trans ?_ (integral_inverse_sq hr hw (by positivity) ha hab)
  apply change_le_integral hab (continuousOn_const.div (by fun_prop)
    (fun t ht => pow_ne_zero _ (hp t ht).ne'))
  intro t ht
  have ht₀ := ha.trans ht.1
  have h := (H.toReference.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)).growth hα hM H.energy H.cone ht₀
  refine ⟨_,H.vel t ht₀,?_⟩
  have hg := grav_le (half_pos (hp t ht)) h
  rw [hα, one_mul, one_add_one_eq_two, Real.rpow_neg (by positivity), Real.rpow_two] at hg
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hM]
  refine (mul_le_mul_of_nonneg_left hg hM.le).trans ?_
  have := hp t ht
  simp only [Pi.div_apply]
  field_simp
  linarith

lemma limit (H : Escape M Y U) (hα : α = 1) :
    ∃ u : Space, Tendsto U atTop (𝓝 u) ∧ ∀ a ≥ 0,
      ‖u - U a‖ ≤ 4*M / (‖U 0‖ * (‖Y 0‖ + a * ‖U 0‖)) := by
  have hsmall : Tendsto (fun a : ℝ => 4*M / (‖U 0‖ * (‖Y 0‖ + a * ‖U 0‖))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_const_mul_atTop_of_pos H.wpos).mpr
      (tendsto_atTop_add_const_left _ _ ((tendsto_mul_const_atTop_of_pos H.wpos).mpr tendsto_id)))
  have h : Cauchy (map U atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨a,ha,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hsmall.eventually_lt_const (half_pos hε))).exists
    refine ⟨Metric.ball (U a) (ε/2),?_,?_⟩
    · change ∀ᶠ b : ℝ in atTop, U b ∈ Metric.ball (U a) (ε/2)
      filter_upwards [eventually_ge_atTop a] with b hab
      rw [Metric.mem_ball,dist_eq_norm]
      exact (H.impulse hα ha hab).trans_lt hb
    · intro x hx y hy
      rw [Metric.mem_ball] at hx hy
      linarith [dist_triangle_right x y (U a)]
  obtain ⟨u,hu⟩ := cauchy_map_iff_exists_tendsto.mp h
  refine ⟨u,hu,fun a ha => le_of_tendsto (hu.sub tendsto_const_nhds).norm ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact H.impulse hα ha hab

lemma integrated (H : Escape M Y U) {u : Space} (hu : ∀ t ≥ 0,
      ‖u - U t‖ ≤ 4*M / (‖U 0‖ * (‖Y 0‖ + t * ‖U 0‖))) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, ‖u - U t‖) ≤
      (4*M / ‖U 0‖^2) * (Real.log (‖Y 0‖ + T * ‖U 0‖) - Real.log ‖Y 0‖) := by
  have hw := H.wpos
  have hr := H.rpos
  let g := fun t : ℝ => 4*M / (‖U 0‖ * (‖Y 0‖ + t * ‖U 0‖))
  have hp (t : ℝ) (ht : t ∈ uIcc 0 T) : 0 < ‖Y 0‖ + t * ‖U 0‖ := by
    rw [uIcc_of_le hT] at ht
    have := ht.1
    positivity
  have hg : ContinuousOn g (uIcc 0 T) :=
    continuousOn_const.div (by fun_prop) fun t ht => (mul_pos hw (hp t ht)).ne'
  have hU : ContinuousOn U (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (H.vel t ht.1).continuousAt.continuousWithinAt
  have hD (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun x => (4*M / ‖U 0‖^2) * Real.log (‖Y 0‖ + x * ‖U 0‖)) (g t) t := by
    have hd := ((((hasDerivAt_id' t).mul_const ‖U 0‖).const_add ‖Y 0‖).log
      (hp t ht).ne').const_mul (4*M / ‖U 0‖^2)
    convert hd using 1
    unfold g
    field_simp
  refine le_trans (intervalIntegral.integral_mono_on hT
    (continuousOn_const.sub hU).norm.intervalIntegrable hg.intervalIntegrable
    (fun t ht => hu t ht.1)) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hg.intervalIntegrable,zero_mul,add_zero,mul_sub]

end Escape

/-- Reference in the momentum variables of the paper. -/
theorem kepler (hα : α = 1) (b : PairMass) (y p : Space)
    (he : 4*b.total ≤ ‖y‖ * ‖initialU b p‖^2)
    (hc : ‖y‖ * ‖initialU b p‖ / 2 ≤ ⟪y,initialU b p⟫) :
    ∃ (Y P : ℝ → Space) (p' : Space), Y 0 = y ∧ P 0 = p ∧
      (∀ t ≥ 0, HasDerivAt Y (b.μ⁻¹ • P t) t ∧
        HasDerivAt P ((-(b.a*b.b)) • grav (Y t)) t ∧
        (‖y‖ + t * (‖p‖ / b.μ))/2 ≤ ‖Y t‖ ∧
        ‖p' - P t‖ ≤ 4*(b.a*b.b) / ((‖p‖ / b.μ) * (‖y‖ + t * (‖p‖ / b.μ)))) ∧
      Tendsto P atTop (𝓝 p') ∧
      ∀ T ≥ 0, (∫ t in (0:ℝ)..T, ‖p' - P t‖) ≤
        (4*(b.a*b.b) / (‖p‖ / b.μ)^2) *
        (Real.log (‖y‖ + T * (‖p‖ / b.μ)) - Real.log ‖y‖) := by
  obtain ⟨Y,U,hY,hU,hr⟩ := reference_exists hα b.total_pos y (initialU b p) he hc
  have H : Escape b.total Y U := ⟨hr,b.total_pos,by rwa [hY,hU],by rwa [hY,hU]⟩
  obtain ⟨u,hu,htail⟩ := H.limit hα
  have hμ := b.μ_pos
  have ht (t : ℝ) : ‖b.μ • u - b.μ • U t‖ = b.μ * ‖u - U t‖ := by
    rw [← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
  refine ⟨Y,fun t => b.μ • U t,b.μ • u,hY,?_,?_,tendsto_const_nhds.smul hu,?_⟩
  · dsimp only
    rw [hU, initialU, smul_inv_smul₀ hμ.ne']
  · intro t h
    refine ⟨?_,?_,?_,?_⟩
    · rw [inv_smul_smul₀ hμ.ne']
      exact H.pos t h
    · have hd := (H.vel t h).const_smul b.μ
      rw [smul_smul, mul_neg, b.reduced] at hd
      exact hd
    · have hg := (hr.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)).growth
        hα b.total_pos H.energy H.cone h
      rwa [hY,hU,initialU_norm] at hg
    · rw [ht]
      refine (mul_le_mul_of_nonneg_left (htail t h) hμ.le).trans ?_
      rw [hY,hU,initialU_norm,← b.reduced,← mul_div_assoc,mul_left_comm]
  · intro T hT
    simp_rw [ht]
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (H.integrated htail hT) hμ.le).trans ?_
    rw [hY,hU,initialU_norm,← b.reduced,← mul_assoc,← mul_div_assoc,mul_left_comm b.μ]

end SixSeven.Flight
