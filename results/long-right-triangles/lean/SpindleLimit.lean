import PathLimit
import FourierDecay
import Spindle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Moser Spindle Weak-Limit Induction and Anti-Alternation

This module formalizes the Part II polynomial-scale initial bound:

1. **Zero-set dichotomy for `Φ` (`phi_zero_dichotomy`, `alternation_forced_of_mean_ge_half`)**:
   when `w > 0` and `Φ(u, v, w) = 0` on `[0, 1]²`, `u + v ≤ 1`, and equality forces
   `(u, v) ∈ {(0, 1), (1, 0)}` and `(2u - 1)² = 1`. Thus if `E[u] = E[v] = p₀ ≥ 1/2`,
   then `p₀ = 1/2`, `E[(u + v - 1)²] = 0`, and `E[(2u - 1)²] = 1`.
2. **Plancherel anti-alternation measure bound (`anti_alternation_direction_measure_bound`,
   `no_alternation_on_pos_measure_dirs`)**: integrating `FourierDecay.antiAlternation_multiplier_lower_bound`
   over a spectral measure `ν` of total mass `e` shows that on any measurable set `E ⊆ [0, 2π]`
   of measure `≥ δ`, `∫_{θ ∈ E} (∫ (2 + 2 cos(ρ cos(θ - φ))) dν) dθ ≥ (δ⁵ / 32000000) * e`.
   Hence `d = 0, e > 0` can occur on at most a null set of directions.
3. **Fullness at scale `r₀` (`fullness_ae_of_edge_rule`)**: if a probability law on the 7
   vertices of a Moser spindle takes values in the 3-colour simplex a.e. and satisfies Eq. (8)
   (`p_u^c ≥ 1/2 → p_v^c = 0`) in both directions along every edge of `Graham.Spindle.edges`,
   then every vertex vector is strictly positive a.e., via `Graham.Spindle.fullness`.
4. **Weighted spindle step (`mean_weight_le_two_sevenths`, `simplex_pos_indicator_ge`,
   `spindle_step_bound`)**: if equal-marginal `[0, 1]`-valued weights on the 7 spindle vertices
   satisfy `Φ(w_u, w_v, q_prev) = 0` with `q_prev ≥ 3/7` a.e. along every edge, then
   `Graham.Spindle.weighted (4/7)` gives `b^c ≤ 2/7`, and the simplex bound gives `q^c ≥ 3/7`
  .
5. **Seven-step induction and contradiction (`spindle_seven_step_induction`,
   `no_failing_scale_of_lower_bound`)**: yields `q_7^c ≥ 3/7` and contradicts positive
   probability of `{∃ c, q_s^c ≤ 2/5}`.
-/

noncomputable section

namespace Graham.SpindleLimit

open MeasureTheory Filter Topology Set
open Graham.PathLimit (Phi Phi_eq_zero_iff)
open Graham.FourierDecay (antiAlternation_multiplier_lower_bound)

/-! ### 1. Zero-set dichotomy for `Φ` and forced alternation -/

/-- when `u, v, w ∈ [0, 1]`, `w > 0`, and `Φ(u, v, w) = 0`,
we have `u + v ≤ 1`, and equality `u + v = 1` forces `(u, v) ∈ {(0, 1), (1, 0)}` and `(2u - 1)² = 1`. -/
theorem phi_zero_dichotomy {u v w : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hPhi : Phi u v w = 0) :
    u + v ≤ 1 ∧ (u + v = 1 → ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ (2 * u - 1) ^ 2 = 1) := by
  have hcases := (Phi_eq_zero_iff hu.1 hv.1 hw.le).mp hPhi
  have hle : u + v ≤ 1 := by
    rcases hcases with rfl | rfl | hw0 | hsum
    · linarith [hv.2]
    · linarith [hu.2]
    · linarith
    · linarith
  refine ⟨hle, fun heq => ?_⟩
  rcases hcases with rfl | rfl | hw0 | hsum
  · exact ⟨Or.inl ⟨rfl, by linarith⟩, by norm_num⟩
  · exact ⟨Or.inr ⟨by linarith, rfl⟩, by
      have hu1 : u = 1 := by linarith
      rw [hu1]; norm_num⟩
  · linarith
  · linarith

/-- if `u, v : Ω → [0, 1]` on a probability space satisfy
`Φ(u, v, w) = 0` a.e. with `w > 0` and `E[u] = E[v] = p₀ ≥ 1/2`, then `p₀ = 1/2`,
`E[(u + v - 1)²] = 0`, and `E[(2u - 1)²] = 1`. -/
theorem alternation_forced_of_mean_ge_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u v : Ω → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1) (hv01 : ∀ ω, v ω ∈ Icc (0 : ℝ) 1)
    {w p₀ : ℝ} (hw : 0 < w)
    (hPhi : ∀ᵐ ω ∂μ, Phi (u ω) (v ω) w = 0)
    (hmu : ∫ ω, u ω ∂μ = p₀) (hmv : ∫ ω, v ω ∂μ = p₀) (hp₀ : (1 / 2 : ℝ) ≤ p₀) :
    p₀ = 1 / 2 ∧
    (∫ ω, (u ω + v ω - 1) ^ 2 ∂μ = 0) ∧
    (∫ ω, (2 * u ω - 1) ^ 2 ∂μ = 1) := by
  have hu_int : Integrable u μ :=
    ⟨hu_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu01 ω).1]; exact (hu01 ω).2)⟩
  have hv_int : Integrable v μ :=
    ⟨hv_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv01 ω).1]; exact (hv01 ω).2)⟩
  have hle_ae : ∀ᵐ ω ∂μ, u ω + v ω ≤ 1 := by
    filter_upwards [hPhi] with ω hω
    exact (phi_zero_dichotomy (hu01 ω) (hv01 ω) hw hω).1
  have hsum_le : ∫ ω, (u ω + v ω) ∂μ ≤ 1 := by
    calc ∫ ω, (u ω + v ω) ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono_ae (hu_int.add hv_int) (integrable_const 1) hle_ae
      _ = 1 := by simp
  have hsum_eq : ∫ ω, (u ω + v ω) ∂μ = 2 * p₀ := by
    rw [integral_add hu_int hv_int, hmu, hmv]; ring
  have hp_eq : p₀ = 1 / 2 := by linarith
  -- Show `1 - (u + v) = 0` a.e. since it is `≥ 0` a.e. and has integral `0`.
  have hdiff_nonneg : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ 1 - (u ω + v ω) := by
    filter_upwards [hle_ae] with ω hω; linarith
  have huv_int : Integrable (fun ω => u ω + v ω) μ := hu_int.add hv_int
  have hdiff_int : Integrable (fun ω => 1 - (u ω + v ω)) μ :=
    (integrable_const 1).sub huv_int
  have hdiff_zero_int : ∫ ω, (1 - (u ω + v ω)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) huv_int, hsum_eq, hp_eq]
    simp
  have hdiff_ae_zero : (fun ω => 1 - (u ω + v ω)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero_int
  have huv_ae : ∀ᵐ ω ∂μ, u ω + v ω = 1 := by
    filter_upwards [hdiff_ae_zero] with ω hω
    change 1 - (u ω + v ω) = 0 at hω
    linarith
  have hd : ∫ ω, (u ω + v ω - 1) ^ 2 ∂μ = 0 := by
    have h0 : (fun ω => (u ω + v ω - 1) ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [huv_ae] with ω hω; rw [hω]; norm_num
    rw [integral_congr_ae h0, integral_zero]
  have he : ∫ ω, (2 * u ω - 1) ^ 2 ∂μ = 1 := by
    have h1 : (fun ω => (2 * u ω - 1) ^ 2) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
      filter_upwards [hPhi, huv_ae] with ω hω hsum
      exact ((phi_zero_dichotomy (hu01 ω) (hv01 ω) hw hω).2 hsum).2
    rw [integral_congr_ae h1]
    simp
  exact ⟨hp_eq, hd, he⟩

/-! ### 2. Plancherel anti-alternation lower bound on direction sets -/

/-- integrating `FourierDecay.antiAlternation_multiplier_lower_bound`
over any finite spectral measure `ν` on `ℝ × ℝ` (radial frequency and angle `(ρ, φ)`). -/
theorem anti_alternation_direction_measure_bound
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    {δ : ℝ} (hδ0 : 0 < δ) (hE_vol : δ ≤ (volume E).toReal) :
    (δ ^ 5 / 32000000) * (ν Set.univ).toReal ≤
      ∫ θ in E, (∫ p : ℝ × ℝ, (2 + 2 * Real.cos (p.1 * Real.cos (θ - p.2))) ∂ν) := by
  -- Use Fubini on `(volume.restrict E).prod ν`.
  have hE_fin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by rw [Measure.restrict_apply_univ]; exact hE_fin⟩
  let K : ℝ × (ℝ × ℝ) → ℝ := fun q => 2 + 2 * Real.cos (q.2.1 * Real.cos (q.1 - q.2.2))
  have hK_cont : Continuous K := by
    unfold K; fun_prop
  have hK_bd : ∀ q, ‖K q‖ ≤ 4 := fun q => by
    rw [Real.norm_eq_abs, abs_le]
    have hc := Real.neg_one_le_cos (q.2.1 * Real.cos (q.1 - q.2.2))
    have hc2 := Real.cos_le_one (q.2.1 * Real.cos (q.1 - q.2.2))
    exact ⟨by linarith, by linarith⟩
  have hK_int : Integrable K ((volume.restrict E).prod ν) :=
    ⟨hK_cont.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 4)
      (Eventually.of_forall hK_bd)⟩
  have hswap : ∫ θ in E, (∫ p : ℝ × ℝ, (2 + 2 * Real.cos (p.1 * Real.cos (θ - p.2))) ∂ν) =
      ∫ p : ℝ × ℝ, (∫ θ in E, (2 + 2 * Real.cos (p.1 * Real.cos (θ - p.2)))) ∂ν :=
    MeasureTheory.integral_integral_swap hK_int
  rw [hswap]
  have hinner_int : Integrable (fun p : ℝ × ℝ => ∫ θ in E, (2 + 2 * Real.cos (p.1 * Real.cos (θ - p.2)))) ν :=
    hK_int.integral_prod_right
  have hconst_le : (δ ^ 5 / 32000000) * (ν Set.univ).toReal =
      ∫ _ : ℝ × ℝ, (δ ^ 5 / 32000000) ∂ν := by
    rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
  rw [hconst_le]
  refine integral_mono (integrable_const _) hinner_int fun p => ?_
  exact antiAlternation_multiplier_lower_bound hE_meas hE_sub hδ0 hE_vol p.1 p.2

/-- if a nonnegative directional discrepancy `d : ℝ → ℝ`
satisfies the Plancherel lower bound `(δ⁵ / 32000000) * e ≤ ∫_{θ ∈ E} 4 * d θ` on every
measurable direction set `E ⊆ (0, 2π)` of measure `≥ δ`, then the small-`d` event has
Lebesgue measure `< δ`; in particular `{θ ∈ (0, 2π) | d θ = 0}` has measure `0` when `e > 0`. -/
theorem no_alternation_on_pos_measure_dirs
    {d : ℝ → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ θ, 0 ≤ d θ)
    {e : ℝ} (he : 0 < e)
    (hplanch : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Ioo (0 : ℝ) (2 * Real.pi) →
      ∀ δ : ℝ, 0 < δ → δ ≤ (volume E).toReal →
      (δ ^ 5 / 32000000) * e ≤ ∫ θ in E, 4 * d θ) :
    (∀ δ : ℝ, 0 < δ →
      volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < (δ ^ 5 / 1200000000) * e} < ENNReal.ofReal δ) ∧
    volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ = 0} = 0 := by
  have hsmall : ∀ δ : ℝ, 0 < δ →
      volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < (δ ^ 5 / 1200000000) * e} < ENNReal.ofReal δ := by
    intro δ hδ0
    let S : Set ℝ := {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < (δ ^ 5 / 1200000000) * e}
    by_contra hge
    push Not at hge
    have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_lt hd_meas measurable_const)
    have hS_sub : S ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
    have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS_sub) (by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hδ_le_vol : δ ≤ (volume S).toReal := by
      have := ENNReal.toReal_mono hS_fin.ne hge
      rwa [ENNReal.toReal_ofReal hδ0.le] at this
    have hlb := hplanch S hS_meas hS_sub δ hδ0 hδ_le_vol
    have hS_vol_le : (volume S).toReal ≤ 2 * Real.pi := by
      have h1 : volume S ≤ volume (Ioo (0 : ℝ) (2 * Real.pi)) := measure_mono hS_sub
      have h2 := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) h1
      rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)] at h2
      exact h2
    have hS_int : IntegrableOn (fun θ => 4 * d θ) S volume := by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
      refine ⟨(measurable_const.mul hd_meas).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 4 * ((δ ^ 5 / 1200000000) * e)) ?_⟩
      rw [ae_restrict_iff' hS_meas]
      exact Eventually.of_forall fun θ hθ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (hd_nonneg θ))]
        linarith [hθ.2]
    have hub : ∫ θ in S, 4 * d θ ≤ (4 * ((δ ^ 5 / 1200000000) * e)) * (volume S).toReal := by
      have hconst_int : IntegrableOn (fun _ : ℝ => 4 * ((δ ^ 5 / 1200000000) * e)) S volume :=
        integrableOn_const (hs := hS_fin.ne)
      calc ∫ θ in S, 4 * d θ
          ≤ ∫ _ in S, (4 * ((δ ^ 5 / 1200000000) * e)) := by
              refine setIntegral_mono_on hS_int hconst_int hS_meas fun θ hθ => ?_
              linarith [hθ.2]
        _ = (volume S).toReal * (4 * ((δ ^ 5 / 1200000000) * e)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = (4 * ((δ ^ 5 / 1200000000) * e)) * (volume S).toReal := by ring
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hcoeff_pos : 0 < δ ^ 5 * e := mul_pos (pow_pos hδ0 5) he
    have hub2 : (4 * ((δ ^ 5 / 1200000000) * e)) * (volume S).toReal ≤
        (4 * ((δ ^ 5 / 1200000000) * e)) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_left hS_vol_le (by positivity)
    have hstrict : (4 * ((δ ^ 5 / 1200000000) * e)) * (2 * Real.pi) < (δ ^ 5 / 32000000) * e := by
      have h1 : (4 * ((δ ^ 5 / 1200000000) * e)) * (2 * Real.pi) <
          (4 * ((δ ^ 5 / 1200000000) * e)) * 8 := by
        have hpos : 0 < 4 * ((δ ^ 5 / 1200000000) * e) := by positivity
        nlinarith
      have h2 : (4 * ((δ ^ 5 / 1200000000) * e)) * 8 = (32 / 1200000000) * (δ ^ 5 * e) := by ring
      have h3 : (δ ^ 5 / 32000000) * e = (1 / 32000000) * (δ ^ 5 * e) := by ring
      rw [h2] at h1
      rw [h3]
      nlinarith
    linarith
  refine ⟨hsmall, ?_⟩
  apply le_antisymm _ bot_le
  by_contra hpos
  push Not at hpos
  have hfin : volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ = 0} < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ h => h.1)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  let v := (volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ = 0}).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos (ne_of_gt hpos) hfin.ne
  have hsub : {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ = 0} ⊆
      {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < (v ^ 5 / 1200000000) * e} := fun θ hθ =>
    ⟨hθ.1, by rw [hθ.2]; positivity⟩
  have hle1 : ENNReal.ofReal v = volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ = 0} :=
    ENNReal.ofReal_toReal hfin.ne
  have hle2 : ENNReal.ofReal v ≤ volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < (v ^ 5 / 1200000000) * e} :=
    hle1.le.trans (measure_mono hsub)
  exact (not_le_of_gt (hsmall v hv_pos)) hle2

/-! ### 3. Fullness at scale `r₀` via the Moser spindle -/

/-- Pointwise fullness on a 7-vertex Moser spindle from simplex values and Eq. (8) on every edge. -/
theorem spindle_fullness_pointwise (p : Fin 7 → Fin 3 → ℝ)
    (hsimplex : ∀ i, (∀ c, 0 ≤ p i c) ∧ ∑ c : Fin 3, p i c = 1)
    (hedge : ∀ e ∈ Graham.Spindle.edges,
      (∀ c, (1 / 2 : ℝ) ≤ p e.1 c → p e.2 c = 0) ∧
      (∀ c, (1 / 2 : ℝ) ≤ p e.2 c → p e.1 c = 0)) :
    ∀ i c, 0 < p i c := by
  -- For each vertex `i`, pick a colour maximizing `p i`.
  have hex_max : ∀ i : Fin 7, ∃ c : Fin 3, ∀ d : Fin 3, p i d ≤ p i c := fun i => by
    obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun c : Fin 3 => p i c) Finset.univ_nonempty
    exact ⟨c, fun d => hc d (Finset.mem_univ d)⟩
  let pick : Fin 7 → Fin 3 := fun i => (hex_max i).choose
  have hpick_max : ∀ i d, p i d ≤ p i (pick i) := fun i => (hex_max i).choose_spec
  have hpick_pos : ∀ i, (1 / 3 : ℝ) ≤ p i (pick i) := fun i => by
    have hsum : p i 0 + p i 1 + p i 2 = 1 := by
      have := (hsimplex i).2
      simpa [Fin.sum_univ_three] using this
    linarith [hpick_max i 0, hpick_max i 1, hpick_max i 2]
  have hnonfull_ge_half : ∀ i, ¬ (∀ c, 0 < p i c) → (1 / 2 : ℝ) ≤ p i (pick i) := fun i hnf => by
    push Not at hnf
    obtain ⟨c₀, hc₀⟩ := hnf
    have hc0_eq : p i c₀ = 0 := le_antisymm hc₀ ((hsimplex i).1 c₀)
    have hsum : p i 0 + p i 1 + p i 2 = 1 := by
      have := (hsimplex i).2
      simpa [Fin.sum_univ_three] using this
    fin_cases c₀ <;> simp at hc0_eq <;> linarith [hpick_max i 0, hpick_max i 1, hpick_max i 2]
  -- Apply `Graham.Spindle.fullness`!
  refine Graham.Spindle.fullness (fun i => ∀ c, 0 < p i c) pick ?_ ?_
  · intro e he
    constructor
    · intro h1
      by_contra h2
      have hge := hnonfull_ge_half e.2 h2
      have hz := (hedge e he).2 (pick e.2) hge
      linarith [h1 (pick e.2)]
    · intro h2
      by_contra h1
      have hge := hnonfull_ge_half e.1 h1
      have hz := (hedge e he).1 (pick e.1) hge
      linarith [h2 (pick e.1)]
  · intro e he hnf heq
    have hge := hnonfull_ge_half e.1 hnf
    have hz := (hedge e he).1 (pick e.1) hge
    rw [heq] at hz
    linarith [hpick_pos e.2]

/-- probabilistic fullness a.e. on the Moser spindle from
simplex values and Eq. (8) holding a.e. along every edge. -/
theorem fullness_ae_of_edge_rule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Fin 7 → Fin 3 → ℝ)
    (hsimplex : ∀ᵐ ω ∂μ, ∀ i, (∀ c, 0 ≤ p ω i c) ∧ ∑ c : Fin 3, p ω i c = 1)
    (hedge : ∀ e ∈ Graham.Spindle.edges, ∀ᵐ ω ∂μ,
      (∀ c, (1 / 2 : ℝ) ≤ p ω e.1 c → p ω e.2 c = 0) ∧
      (∀ c, (1 / 2 : ℝ) ≤ p ω e.2 c → p ω e.1 c = 0)) :
    ∀ᵐ ω ∂μ, ∀ i c, 0 < p ω i c := by
  have hall_edges : ∀ᵐ ω ∂μ, ∀ e ∈ Graham.Spindle.edges,
      (∀ c, (1 / 2 : ℝ) ≤ p ω e.1 c → p ω e.2 c = 0) ∧
      (∀ c, (1 / 2 : ℝ) ≤ p ω e.2 c → p ω e.1 c = 0) :=
    (ae_ball_iff (Set.to_countable ({e | e ∈ Graham.Spindle.edges}))).mpr hedge
  filter_upwards [hsimplex, hall_edges] with ω hs he
  exact spindle_fullness_pointwise (p ω) hs he

/-! ### 4. Weighted Moser spindle step (`b ≤ 2/7`, `q ≥ 3/7`) -/

/-- pointwise simplex inequality
`1_{v c > 0} ≥ 1 - ∑_{d ≠ c} 1_{v d ≥ 1/2}` for any point `v` in the 3-colour simplex. -/
theorem simplex_pos_indicator_ge {v : Fin 3 → ℝ}
    (hv0 : ∀ c, 0 ≤ v c) (hvsum : ∑ c : Fin 3, v c = 1) (c : Fin 3) :
    1 - ∑ d ∈ Finset.univ.erase c, (if (1 / 2 : ℝ) ≤ v d then (1 : ℝ) else 0) ≤
      if 0 < v c then (1 : ℝ) else 0 := by
  by_cases hpos : 0 < v c
  · simp only [hpos, ↓reduceIte]
    have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.univ.erase c, (if (1 / 2 : ℝ) ≤ v d then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
    linarith
  · simp only [hpos, ↓reduceIte]
    have hvc0 : v c = 0 := le_antisymm (not_lt.mp hpos) (hv0 c)
    have hsum3 : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_three] using hvsum
    -- At least one `d ≠ c` satisfies `v d ≥ 1/2`, so the erased sum is `≥ 1`.
    have hex : ∃ d ∈ Finset.univ.erase c, (1 / 2 : ℝ) ≤ v d := by
      fin_cases c <;> simp at hvc0
      · rcases le_total (v 1) (v 2) with h | h
        · exact ⟨2, by decide, by linarith⟩
        · exact ⟨1, by decide, by linarith⟩
      · rcases le_total (v 0) (v 2) with h | h
        · exact ⟨2, by decide, by linarith⟩
        · exact ⟨0, by decide, by linarith⟩
      · rcases le_total (v 0) (v 1) with h | h
        · exact ⟨1, by decide, by linarith⟩
        · exact ⟨0, by decide, by linarith⟩
    obtain ⟨d₀, hd₀_mem, hd₀_ge⟩ := hex
    have hterm : (1 : ℝ) ≤ ∑ d ∈ Finset.univ.erase c, (if (1 / 2 : ℝ) ≤ v d then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = (if (1 / 2 : ℝ) ≤ v d₀ then (1 : ℝ) else 0) := by
            simp only [hd₀_ge, ↓reduceIte]
        _ ≤ ∑ d ∈ Finset.univ.erase c, (if (1 / 2 : ℝ) ≤ v d then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun d => if (1 / 2 : ℝ) ≤ v d then (1 : ℝ) else 0)
              (fun d _ => by split_ifs <;> norm_num) hd₀_mem
    linarith

/-- if `[0, 1]`-valued equal-marginal weights on the 7 vertices
of a Moser spindle satisfy `w_u > 0 → w_v > 0 → w_u + w_v ≤ 4/7` a.e. along every edge,
then their common mean `b` satisfies `b ≤ 2/7`. -/
theorem mean_weight_le_two_sevenths {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : Ω → Fin 7 → ℝ} (hw_meas : ∀ i, Measurable (fun ω => w ω i))
    (hw01 : ∀ ω i, w ω i ∈ Icc (0 : ℝ) 1)
    {b : ℝ} (hmean : ∀ i, ∫ ω, w ω i ∂μ = b)
    (hedge : ∀ e ∈ Graham.Spindle.edges, ∀ᵐ ω ∂μ,
      0 < w ω e.1 → 0 < w ω e.2 → w ω e.1 + w ω e.2 ≤ 4 / 7) :
    b ≤ 2 / 7 := by
  have hint : ∀ i : Fin 7, Integrable (fun ω => w ω i) μ := fun i =>
    ⟨(hw_meas i).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw01 ω i).1]; exact (hw01 ω i).2)⟩
  have hall_edges : ∀ᵐ ω ∂μ, ∀ e ∈ Graham.Spindle.edges,
      0 < w ω e.1 → 0 < w ω e.2 → w ω e.1 + w ω e.2 ≤ 4 / 7 :=
    (ae_ball_iff (Set.to_countable ({e | e ∈ Graham.Spindle.edges}))).mpr hedge
  have hsum_ae : ∀ᵐ ω ∂μ, (∑ i : Fin 7, w ω i) ≤ 2 := by
    filter_upwards [hall_edges] with ω hω
    have hw_bd := (Graham.Spindle.weighted (4 / 7) (Or.inl rfl) (w ω) (hw01 ω) hω).1
    linarith
  have hsum_int : Integrable (fun ω => ∑ i : Fin 7, w ω i) μ :=
    integrable_finsetSum Finset.univ fun i _ => hint i
  have h7b : 7 * b = ∫ ω, (∑ i : Fin 7, w ω i) ∂μ := by
    rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hle : ∫ ω, (∑ i : Fin 7, w ω i) ∂μ ≤ 2 := by
    calc ∫ ω, (∑ i : Fin 7, w ω i) ∂μ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ :=
          integral_mono_ae hsum_int (integrable_const 2) hsum_ae
      _ = 2 := by simp
  linarith

/-- one full inductive step of the spindle bound from Eq. (7)
(`Φ(w_u, w_v, q_prev) = 0` a.e. with `q_prev ≥ 3/7` a.e.) to `b^c ≤ 2/7` and `q^c ≥ 3/7`. -/
theorem spindle_step_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : Ω → Fin 7 → Fin 3 → ℝ} (hw_meas : ∀ i c, Measurable (fun ω => w ω i c))
    (hw01 : ∀ ω i c, w ω i c ∈ Icc (0 : ℝ) 1)
    {q_prev : Ω → (Fin 7 × Fin 7) → Fin 3 → ℝ}
    (hq_prev : ∀ e ∈ Graham.Spindle.edges, ∀ c : Fin 3, ∀ᵐ ω ∂μ, (3 / 7 : ℝ) ≤ q_prev ω e c)
    (hPhi : ∀ e ∈ Graham.Spindle.edges, ∀ c : Fin 3, ∀ᵐ ω ∂μ,
      Phi (w ω e.1 c) (w ω e.2 c) (q_prev ω e c) = 0)
    {b q_cur : Fin 3 → ℝ}
    (hmean : ∀ i c, ∫ ω, w ω i c ∂μ = b c)
    (hq_ge : ∀ c : Fin 3, 1 - ∑ d ∈ Finset.univ.erase c, b d ≤ q_cur c) :
    (∀ c : Fin 3, b c ≤ 2 / 7) ∧ (∀ c : Fin 3, (3 / 7 : ℝ) ≤ q_cur c) := by
  have hb : ∀ c : Fin 3, b c ≤ 2 / 7 := fun c => by
    refine mean_weight_le_two_sevenths μ (fun i => hw_meas i c) (fun ω i => hw01 ω i c)
      (fun i => hmean i c) fun e he => ?_
    filter_upwards [hq_prev e he c, hPhi e he c] with ω hq hP hpos1 hpos2
    have hcases := (Phi_eq_zero_iff (hw01 ω e.1 c).1 (hw01 ω e.2 c).1 (by linarith)).mp hP
    rcases hcases with h1 | h2 | h3 | hsum
    · linarith
    · linarith
    · linarith
    · linarith
  refine ⟨hb, fun c => ?_⟩
  have hsum_le : ∑ d ∈ Finset.univ.erase c, b d ≤ 4 / 7 := by
    have hcard : (Finset.univ.erase c : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    calc ∑ d ∈ Finset.univ.erase c, b d
        ≤ ∑ _d ∈ Finset.univ.erase c, (2 / 7 : ℝ) := Finset.sum_le_sum fun d _ => hb d
      _ = 4 / 7 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  linarith [hq_ge c]

/-! ### 5. Seven-step induction and contradiction with failing scale -/

/-- induction through all scales `i = 0, …, 7` (in fact all `i : ℕ`). -/
theorem spindle_seven_step_induction
    (b q : ℕ → Fin 3 → ℝ)
    (hbase : ∀ c, (3 / 7 : ℝ) ≤ q 0 c)
    (hstep : ∀ i : ℕ, (∀ c, (3 / 7 : ℝ) ≤ q i c) →
      (∀ c, b (i + 1) c ≤ 2 / 7) ∧ (∀ c, 1 - ∑ d ∈ Finset.univ.erase c, b (i + 1) d ≤ q (i + 1) c)) :
    ∀ i : ℕ, (∀ c, (3 / 7 : ℝ) ≤ q i c) ∧ (1 ≤ i → ∀ c, b i c ≤ 2 / 7) := by
  intro i
  induction i with
  | zero => exact ⟨hbase, fun h => by omega⟩
  | succ i ih =>
    obtain ⟨hb, hq⟩ := hstep i ih.1
    refine ⟨fun c => ?_, fun _ => hb⟩
    have hsum_le : ∑ d ∈ Finset.univ.erase c, b (i + 1) d ≤ 4 / 7 := by
      have hcard : (Finset.univ.erase c : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      calc ∑ d ∈ Finset.univ.erase c, b (i + 1) d
          ≤ ∑ _d ∈ Finset.univ.erase c, (2 / 7 : ℝ) := Finset.sum_le_sum fun d _ => hb d
        _ = 4 / 7 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    linarith [hq c]

/-- once the limiting `q_s^c` is bounded below a.e. by `3/7`,
the failing event `{∃ c, q_s^c ≤ 2/5}` has probability `0`, contradicting any positive-probability
counterexample sequence. -/
theorem no_failing_scale_of_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q_s : Ω → Fin 3 → ℝ}
    (hge : ∀ c : Fin 3, ∀ᵐ ω ∂μ, (3 / 7 : ℝ) ≤ q_s ω c) :
    μ {ω | ∃ c : Fin 3, q_s ω c ≤ 2 / 5} = 0 := by
  have hall : ∀ᵐ ω ∂μ, ∀ c : Fin 3, (3 / 7 : ℝ) ≤ q_s ω c := ae_all_iff.mpr hge
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hall)
  change ¬ ∀ c : Fin 3, (3 / 7 : ℝ) ≤ q_s ω c
  push Not
  obtain ⟨c, hc⟩ := hω
  exact ⟨c, by linarith⟩

#print axioms phi_zero_dichotomy
#print axioms alternation_forced_of_mean_ge_half
#print axioms anti_alternation_direction_measure_bound
#print axioms no_alternation_on_pos_measure_dirs
#print axioms spindle_fullness_pointwise
#print axioms fullness_ae_of_edge_rule
#print axioms simplex_pos_indicator_ge
#print axioms mean_weight_le_two_sevenths
#print axioms spindle_step_bound
#print axioms spindle_seven_step_induction
#print axioms no_failing_scale_of_lower_bound

end Graham.SpindleLimit
