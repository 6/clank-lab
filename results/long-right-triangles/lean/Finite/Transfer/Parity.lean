import Finite.Transfer.Frequencies
import Separation

/-! Appendices D–E.
Proves event continuity in probability for `{p(x) = 1/2}` using explicit tent
approximations, combines it with `Graham.Germs.patches` and `Graham.separate`
to exclude `(1/2, 1/2, 1/2)` marginals on any `(1, H, √(1+H²))` triangle
(both orientations) almost surely. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Graham.Transfer.Parity
open OAI OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor
open Graham.Transfer.LabelModel Graham.Transfer.Frequencies Graham.Germs Graham.Axes

section Tent

private def tent (k : ℕ) (r : ℝ) : ℝ :=
  max 0 (1 - (k : ℝ) * |r - 1 / 2|)

private lemma tent_nonneg (k : ℕ) (r : ℝ) : 0 ≤ tent k r := le_max_left _ _

private lemma tent_le_one (k : ℕ) (r : ℝ) : tent k r ≤ 1 := by
  unfold tent
  apply max_le zero_le_one
  have : 0 ≤ (k : ℝ) * |r - 1 / 2| := mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)
  linarith

private lemma tent_lip (k : ℕ) (r s : ℝ) : |tent k r - tent k s| ≤ (k : ℝ) * |r - s| := by
  unfold tent
  have hmax (u v : ℝ) : |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact abs_nonneg _
  have h1 := hmax (1 - (k : ℝ) * |r - 1 / 2|) (1 - (k : ℝ) * |s - 1 / 2|)
  have h2 : |(1 - (k : ℝ) * |r - 1 / 2|) - (1 - (k : ℝ) * |s - 1 / 2|)| =
      (k : ℝ) * abs (|s - 1 / 2| - |r - 1 / 2|) := by
    rw [show (1 - (k : ℝ) * |r - 1 / 2|) - (1 - (k : ℝ) * |s - 1 / 2|) =
        (k : ℝ) * (|s - 1 / 2| - |r - 1 / 2|) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h3 : abs (|s - 1 / 2| - |r - 1 / 2|) ≤ |r - s| := by
    have := abs_abs_sub_abs_le_abs_sub (s - 1 / 2) (r - 1 / 2)
    rw [show (s - 1 / 2) - (r - 1 / 2) = s - r by ring, abs_sub_comm s r] at this
    exact this
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)))

private lemma tent_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ => tent k r) atTop (𝓝 (if r = 1 / 2 then (1 : ℝ) else 0)) := by
  by_cases hr : r = 1 / 2
  · subst hr
    simp only [↓reduceIte, tent, sub_self, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one]
    exact tendsto_const_nhds
  · simp only [hr, ↓reduceIte]
    have hpos : 0 < |r - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hr)
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / |r - 1 / 2|)
    apply tendsto_atTop_of_eventually_const (i₀ := K)
    intro k hk
    have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 1 / |r - 1 / 2| < (k : ℝ) := hK.trans_le hk'
    rw [div_lt_iff₀ hpos] at h1
    unfold tent
    exact max_eq_left (by linarith)

private lemma tent_continuous (k : ℕ) : Continuous (tent k) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul
    ((continuous_id.sub continuous_const).abs)))

end Tent

section ParityExclusion
variable [HeightParam] (ω₀ : AvoidSpace)

private def halfInd (r : ℝ) : ℝ := if r = 1 / 2 then 1 else 0

omit [HeightParam] in
private lemma measurable_halfInd : Measurable halfInd :=
  Measurable.ite (measurableSet_singleton (1 / 2 : ℝ)) measurable_const measurable_const

/-- Event continuity in probability: as `x n → x₀` in `E`, the probability that `p(x₀) = 1/2`
while `p(x n) ≠ 1/2` tends to `0`. -/
lemma half_event_tendsto (i : Fin 3) (x₀ : E) (x : ℕ → E) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => (avoidMeasure ω₀).real
      {η : AvoidSpace | pMap ω₀ η x₀ i = 1 / 2 ∧ pMap ω₀ η (x n) i ≠ 1 / 2}) atTop (𝓝 0) := by
  let μ := avoidMeasure ω₀
  let μ₀ : Measure ℝ := μ.map (fun η => pMap ω₀ η 0 i)
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pMap_apply ω₀ 0 i).aemeasurable).mpr inferInstance
  have hlaw (z : E) : μ.map (fun η => pMap ω₀ η z i) = μ₀ := by
    have h1 := congrArg (Measure.map (fun v : Fin 3 → ℝ => v i)) (pMap_one_site_law ω₀ z)
    rwa [Measure.map_map (measurable_pi_apply i) (measurable_pMap_site ω₀ z),
      Measure.map_map (measurable_pi_apply i) (measurable_pMap_site ω₀ 0)] at h1
  -- Show `∫ |tent k r - halfInd r| ∂μ₀ → 0`
  have htent_L1 : Tendsto (fun k : ℕ => ∫ r, |tent k r - halfInd r| ∂μ₀) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (2 : ℝ))
      (fun k => ((tent_continuous k).measurable.sub measurable_halfInd).abs.aestronglyMeasurable)
      (integrable_const (2 : ℝ) (μ := μ₀))
      (fun k => .of_forall fun r => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := tent_nonneg k r
        have h2 := tent_le_one k r
        dsimp [halfInd]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
      (.of_forall fun r => by
        have h := ((tent_tendsto r).sub (tendsto_const_nhds (x := halfInd r))).abs
        simpa [halfInd] using h)
    simpa using hdom
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htent_L1 (ε / 3) (by positivity)
  have hk_bound : ∫ r, |tent k r - halfInd r| ∂μ₀ < ε / 3 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
    exact this
  -- Use L² continuity of `P_vec · i` at `x₀`
  have hp_tend : Tendsto (fun n => ‖P_vec ω₀ (x n) i - P_vec ω₀ x₀ i‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (((P_vec_continuous ω₀ i).tendsto x₀).comp hx))
  have hkp : Tendsto (fun n => (k : ℝ) * ‖P_vec ω₀ (x n) i - P_vec ω₀ x₀ i‖) atTop (𝓝 0) := by
    simpa using hp_tend.const_mul (k : ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hkp (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hkn : (k : ℝ) * ‖P_vec ω₀ (x n) i - P_vec ω₀ x₀ i‖ < ε / 3 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))] at this
    exact this
  -- Bound the event probability by `∫ |halfInd (p_0) - halfInd (p_n)| ∂μ`
  let E_n : Set AvoidSpace := {η | pMap ω₀ η x₀ i = 1 / 2 ∧ pMap ω₀ η (x n) i ≠ 1 / 2}
  have hEm : MeasurableSet E_n :=
    ((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pMap_apply ω₀ x₀ i)).inter
    ((measurableSet_singleton (1 / 2 : ℝ)).compl.preimage (measurable_pMap_apply ω₀ (x n) i))
  have hint_diff : Integrable (fun η => |halfInd (pMap ω₀ η x₀ i) - halfInd (pMap ω₀ η (x n) i)|) μ :=
    Integrable.of_bound
      (((measurable_halfInd.comp (measurable_pMap_apply ω₀ x₀ i)).sub
        (measurable_halfInd.comp (measurable_pMap_apply ω₀ (x n) i))).abs.aestronglyMeasurable)
      2 (.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_abs]
        dsimp [halfInd]; split_ifs <;> norm_num)
  have hprob_le : μ.real E_n ≤ ∫ η, |halfInd (pMap ω₀ η x₀ i) - halfInd (pMap ω₀ η (x n) i)| ∂μ := by
    rw [← integral_indicator_one hEm]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hEm) hint_diff
    intro η
    by_cases hη : η ∈ E_n
    · rw [Set.indicator_of_mem hη]
      dsimp [E_n] at hη
      simp only [halfInd, hη.1, hη.2, ↓reduceIte, sub_zero, abs_one, le_rfl]
    · rw [Set.indicator_of_notMem hη]
      exact abs_nonneg _
  -- Triangle inequality with `tent k`
  have ht1_int : Integrable (fun η => |halfInd (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η x₀ i)|) μ :=
    Integrable.of_bound
      (((measurable_halfInd.comp (measurable_pMap_apply ω₀ x₀ i)).sub
        ((tent_continuous k).measurable.comp (measurable_pMap_apply ω₀ x₀ i))).abs.aestronglyMeasurable)
      2 (.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := tent_nonneg k (pMap ω₀ η x₀ i)
        have h2 := tent_le_one k (pMap ω₀ η x₀ i)
        dsimp [halfInd]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have ht2_int : Integrable (fun η => |tent k (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η (x n) i)|) μ :=
    Integrable.of_bound
      ((((tent_continuous k).measurable.comp (measurable_pMap_apply ω₀ x₀ i)).sub
        ((tent_continuous k).measurable.comp (measurable_pMap_apply ω₀ (x n) i))).abs.aestronglyMeasurable)
      2 (.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := tent_nonneg k (pMap ω₀ η x₀ i); have h2 := tent_le_one k (pMap ω₀ η x₀ i)
        have h3 := tent_nonneg k (pMap ω₀ η (x n) i); have h4 := tent_le_one k (pMap ω₀ η (x n) i)
        rw [abs_le]; constructor <;> linarith)
  have ht3_int : Integrable (fun η => |tent k (pMap ω₀ η (x n) i) - halfInd (pMap ω₀ η (x n) i)|) μ :=
    Integrable.of_bound
      ((((tent_continuous k).measurable.comp (measurable_pMap_apply ω₀ (x n) i)).sub
        (measurable_halfInd.comp (measurable_pMap_apply ω₀ (x n) i))).abs.aestronglyMeasurable)
      2 (.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := tent_nonneg k (pMap ω₀ η (x n) i)
        have h2 := tent_le_one k (pMap ω₀ η (x n) i)
        dsimp [halfInd]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have htri : ∫ η, |halfInd (pMap ω₀ η x₀ i) - halfInd (pMap ω₀ η (x n) i)| ∂μ ≤
      (∫ η, |halfInd (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η x₀ i)| ∂μ) +
      (∫ η, |tent k (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η (x n) i)| ∂μ) +
      (∫ η, |tent k (pMap ω₀ η (x n) i) - halfInd (pMap ω₀ η (x n) i)| ∂μ) := by
    have h12 : Integrable (fun η => |halfInd (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η x₀ i)| +
        |tent k (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η (x n) i)|) μ := ht1_int.add ht2_int
    rw [← integral_add ht1_int ht2_int, ← integral_add h12 ht3_int]
    apply integral_mono hint_diff (h12.add ht3_int)
    intro η
    simp only [Pi.add_apply]
    have h1 := abs_sub_le (halfInd (pMap ω₀ η x₀ i)) (tent k (pMap ω₀ η x₀ i)) (halfInd (pMap ω₀ η (x n) i))
    have h2 := abs_sub_le (tent k (pMap ω₀ η x₀ i)) (tent k (pMap ω₀ η (x n) i)) (halfInd (pMap ω₀ η (x n) i))
    linarith
  have hm_th (ν : Measure ℝ) : AEStronglyMeasurable (fun r => |tent k r - halfInd r|) ν :=
    (((tent_continuous k).measurable.sub measurable_halfInd).abs.aestronglyMeasurable)
  have hterm1 : (∫ η, |halfInd (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η x₀ i)| ∂μ) =
      ∫ r, |tent k r - halfInd r| ∂μ₀ := by
    rw [← hlaw x₀, integral_map (measurable_pMap_apply ω₀ x₀ i).aemeasurable (hm_th _)]
    congr 1; funext η; exact abs_sub_comm _ _
  have hterm3 : (∫ η, |tent k (pMap ω₀ η (x n) i) - halfInd (pMap ω₀ η (x n) i)| ∂μ) =
      ∫ r, |tent k r - halfInd r| ∂μ₀ := by
    rw [← hlaw (x n), integral_map (measurable_pMap_apply ω₀ (x n) i).aemeasurable (hm_th _)]
  have hterm2 : (∫ η, |tent k (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η (x n) i)| ∂μ) ≤
      (k : ℝ) * ‖P_vec ω₀ (x n) i - P_vec ω₀ x₀ i‖ := by
    let dLp : Hilbert ω₀ := P_vec ω₀ (x n) i - P_vec ω₀ x₀ i
    have hm1 : MemLp (fun η => ‖dLp η‖) 2 μ := (Lp.memLp dLp).norm
    have hint_d : Integrable (fun η => (k : ℝ) * ‖dLp η‖) μ :=
      (hm1.integrable one_le_two).const_mul (k : ℝ)
    have hle1 : (∫ η, |tent k (pMap ω₀ η x₀ i) - tent k (pMap ω₀ η (x n) i)| ∂μ) ≤
        ∫ η, (k : ℝ) * ‖dLp η‖ ∂μ := by
      apply integral_mono_ae ht2_int hint_d
      filter_upwards [Lp.coeFn_sub (P_vec ω₀ (x n) i) (P_vec ω₀ x₀ i)] with η hη
      have hlip := tent_lip k (pMap ω₀ η x₀ i) (pMap ω₀ η (x n) i)
      refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
      rw [abs_sub_comm, hη]
      change |(P_vec ω₀ (x n) i η - P_vec ω₀ x₀ i η).re| ≤ ‖P_vec ω₀ (x n) i η - P_vec ω₀ x₀ i η‖
      exact Complex.abs_re_le_norm _
    rw [integral_const_mul] at hle1
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
    -- Cauchy-Schwarz: `∫ ‖dLp‖ ≤ ‖dLp‖_{L²}` on probability measure `μ`
    let aR : Lp ℝ 2 μ := hm1.toLp (fun η => ‖dLp η‖)
    let oneR : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have hinner : ∫ η, ‖dLp η‖ ∂μ = ⟪aR, oneR⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm1.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp] with η ha h1
      rw [ha, h1, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner]
    have ha_norm : ‖aR‖ = ‖dLp‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
      exact Lp.aestronglyMeasurable _
    have h1_norm : ‖oneR‖ = 1 := by
      rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
      simp
    calc
      ⟪aR, oneR⟫_ℝ ≤ |⟪aR, oneR⟫_ℝ| := le_abs_self _
      _ ≤ ‖aR‖ * ‖oneR‖ := abs_real_inner_le_norm aR oneR
      _ = ‖dLp‖ := by rw [ha_norm, h1_norm, mul_one]
  linarith

open Classical in
private def toE (seq : ℕ → ℂ) (n : ℕ) : E :=
  if h : seq n ∈ E then ⟨seq n, h⟩ else 0

private lemma tendsto_toE {seq : ℕ → ℂ} {x₀ : E}
    (he : ∀ᶠ n in atTop, seq n ∈ E) (ht : Tendsto seq atTop (𝓝 (x₀ : ℂ))) :
    Tendsto (toE seq) atTop (𝓝 x₀) := by
  rw [tendsto_subtype_rng]
  refine ht.congr' ?_
  filter_upwards [he] with n hn
  simp [toE, hn]

/-- Lines 1249–1397: No colour can simultaneously have local probability `1/2` at `(0, 1, ±iH)`
with positive probability. -/
theorem half_triple_prob_zero (hh : 1 < HeightParam.val) {w : E} (hw : w = zH ∨ w = -zH)
    (i : Fin 3) :
    (avoidMeasure ω₀).real
      {η : AvoidSpace | pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η 1 i = 1 / 2 ∧ pMap ω₀ η w i = 1 / 2} = 0 := by
  classical
  let μ := avoidMeasure ω₀
  let A : Set AvoidSpace :=
    {η | pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η 1 i = 1 / 2 ∧ pMap ω₀ η w i = 1 / 2}
  by_contra hne
  have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hw0 : (w : ℂ) ≠ 0 := by
    have hh0 : 0 < HeightParam.val := by linarith
    rcases hw with rfl | rfl
    · exact Subtype.coe_ne_coe.mpr (zH_ne_zero hh0)
    · exact Subtype.coe_ne_coe.mpr (neg_zH_ne_zero hh0)
  have hw1 : (w : ℂ) ≠ 1 := by
    rcases hw with rfl | rfl
    · exact Subtype.coe_ne_coe.mpr zH_ne_one
    · exact Subtype.coe_ne_coe.mpr neg_zH_ne_one
  obtain ⟨d, S, hd0, hfreq⟩ :=
    Graham.Germs.patches (Graham.Height.closed HeightParam.val) w.property hw0 hw1
  -- Convergence of all finitely many sites used in the patch
  have hd_tend : Tendsto (toE (site d)) atTop (𝓝 (0 : E)) :=
    tendsto_toE (site_spec d).1 (site_spec d).2.1
  have h1_tend (j : G E × U E) : Tendsto (toE (site j.1)) atTop (𝓝 (0 : E)) :=
    tendsto_toE (site_spec j.1).1 (site_spec j.1).2.1
  have h2_tend (j : G E × U E) :
      Tendsto (toE (fun n => site j.1 n + turn j.2 n)) atTop (𝓝 (1 : E)) := by
    apply tendsto_toE
    · filter_upwards [(site_spec j.1).1, (turn_spec j.2).1] with n hs ht
      exact E.add_mem hs ht.1
    · simpa using (site_spec j.1).2.1.add (turn_spec j.2).2.1
  have h3_tend (j : G E × U E) :
      Tendsto (toE (fun n => site j.1 n + (w : ℂ) * turn j.2 n)) atTop (𝓝 w) := by
    apply tendsto_toE
    · filter_upwards [(site_spec j.1).1, (turn_spec j.2).1] with n hs ht
      exact E.add_mem hs (E.mul_mem w.property ht.1)
    · simpa using (site_spec j.1).2.1.add (tendsto_const_nhds.mul (turn_spec j.2).2.1)
  -- Define the finite list of bad difference sets at index `n`
  let badD (n : ℕ) : Set AvoidSpace :=
    {η | pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η (toE (site d) n) i ≠ 1 / 2}
  let bad1 (j : G E × U E) (n : ℕ) : Set AvoidSpace :=
    {η | pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η (toE (site j.1) n) i ≠ 1 / 2}
  let bad2 (j : G E × U E) (n : ℕ) : Set AvoidSpace :=
    {η | pMap ω₀ η 1 i = 1 / 2 ∧ pMap ω₀ η (toE (fun m => site j.1 m + turn j.2 m) n) i ≠ 1 / 2}
  let bad3 (j : G E × U E) (n : ℕ) : Set AvoidSpace :=
    {η | pMap ω₀ η w i = 1 / 2 ∧ pMap ω₀ η (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i ≠ 1 / 2}
  let badSum (n : ℕ) : ℝ :=
    μ.real (badD n) + ∑ j ∈ S, (μ.real (bad1 j n) + μ.real (bad2 j n) + μ.real (bad3 j n))
  have hbad_tend : Tendsto badSum atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => μ.real (badD n)) atTop (𝓝 0) :=
      half_event_tendsto ω₀ i 0 (toE (site d)) hd_tend
    have hs : Tendsto (fun n => ∑ j ∈ S, (μ.real (bad1 j n) + μ.real (bad2 j n) + μ.real (bad3 j n)))
        atTop (𝓝 0) := by
      have h := tendsto_finsetSum S fun j _ =>
        ((half_event_tendsto ω₀ i 0 _ (h1_tend j)).add
         (half_event_tendsto ω₀ i 1 _ (h2_tend j))).add
         (half_event_tendsto ω₀ i w _ (h3_tend j))
      simpa only [add_zero, Finset.sum_const_zero] using h
    simpa only [badSum, add_zero] using h0.add hs
  have hev : ∀ᶠ n in atTop, badSum n < μ.real A :=
    hbad_tend.eventually (gt_mem_nhds hpos)
  obtain ⟨n, ⟨hdE, hdne, hSin, hpatch⟩, hsmall⟩ := (hfreq.and_eventually hev).exists
  -- Define the good probability-array event `B_n ⊆ (E → Fin 3 → ℝ)` at this `n`
  let B_n : Set (E → Fin 3 → ℝ) :=
    {v | v 0 i = 1 / 2 ∧ v 1 i = 1 / 2 ∧ v w i = 1 / 2 ∧
      v (toE (site d) n) i = 1 / 2 ∧
      ∀ j ∈ S, v (toE (site j.1) n) i = 1 / 2 ∧
        v (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2 ∧
        v (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2}
  have hBn_meas : MeasurableSet B_n := by
    have mEq (z : E) : MeasurableSet {v : E → Fin 3 → ℝ | v z i = 1 / 2} :=
      (measurableSet_singleton (1 / 2 : ℝ)).preimage ((measurable_pi_apply i).comp (measurable_pi_apply z))
    have hfin : MeasurableSet {v : E → Fin 3 → ℝ | ∀ j ∈ S,
        v (toE (site j.1) n) i = 1 / 2 ∧
        v (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2 ∧
        v (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2} := by
      have heq : {v : E → Fin 3 → ℝ | ∀ j ∈ S,
          v (toE (site j.1) n) i = 1 / 2 ∧
          v (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2 ∧
          v (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2} =
          ⋂ j ∈ S, ({v | v (toE (site j.1) n) i = 1 / 2} ∩
            ({v | v (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2} ∩
             {v | v (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2})) := by
        ext v; simp
      rw [heq]
      exact Finset.measurableSet_biInter S fun j _ => (mEq _).inter ((mEq _).inter (mEq _))
    exact (mEq 0).inter ((mEq 1).inter ((mEq w).inter ((mEq _).inter hfin)))
  have hsub : A ⊆ pMap ω₀ ⁻¹' B_n ∪ (badD n ∪ ⋃ j ∈ S, (bad1 j n ∪ bad2 j n ∪ bad3 j n)) := by
    intro η hη
    by_cases hB : η ∈ pMap ω₀ ⁻¹' B_n
    · exact Or.inl hB
    · right
      change ¬ (pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η 1 i = 1 / 2 ∧ pMap ω₀ η w i = 1 / 2 ∧
        pMap ω₀ η (toE (site d) n) i = 1 / 2 ∧
        ∀ j ∈ S, pMap ω₀ η (toE (site j.1) n) i = 1 / 2 ∧
          pMap ω₀ η (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2 ∧
          pMap ω₀ η (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2) at hB
      by_cases hdd : pMap ω₀ η (toE (site d) n) i = 1 / 2
      · right
        have hex : ∃ j ∈ S, ¬ (pMap ω₀ η (toE (site j.1) n) i = 1 / 2 ∧
            pMap ω₀ η (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2 ∧
            pMap ω₀ η (toE (fun m => site j.1 m + (w : ℂ) * turn j.2 m) n) i = 1 / 2) := by
          by_contra! hall
          exact hB ⟨hη.1, hη.2.1, hη.2.2, hdd, hall⟩
        obtain ⟨j, hjS, hnot⟩ := hex
        refine Set.mem_iUnion₂.mpr ⟨j, hjS, ?_⟩
        by_cases h1 : pMap ω₀ η (toE (site j.1) n) i = 1 / 2
        · by_cases h2 : pMap ω₀ η (toE (fun m => site j.1 m + turn j.2 m) n) i = 1 / 2
          · exact Or.inr ⟨hη.2.2, fun h3 => hnot ⟨h1, h2, h3⟩⟩
          · exact Or.inl (Or.inr ⟨hη.2.1, h2⟩)
        · exact Or.inl (Or.inl ⟨hη.1, h1⟩)
      · exact Or.inl ⟨hη.1, hdd⟩
  have hBn_pos : 0 < (pLaw ω₀) B_n := by
    by_contra h0
    have hBn0 : (pLaw ω₀) B_n = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hpre0 : μ (pMap ω₀ ⁻¹' B_n) = 0 := by
      rwa [Measure.map_apply (measurable_pMap ω₀) hBn_meas] at hBn0
    have hle_real : μ.real A ≤ badSum n := by
      calc
        μ.real A ≤ μ.real (pMap ω₀ ⁻¹' B_n ∪ (badD n ∪ ⋃ j ∈ S, (bad1 j n ∪ bad2 j n ∪ bad3 j n))) :=
          measureReal_mono hsub
        _ ≤ μ.real (pMap ω₀ ⁻¹' B_n) + μ.real (badD n ∪ ⋃ j ∈ S, (bad1 j n ∪ bad2 j n ∪ bad3 j n)) :=
          measureReal_union_le _ _
        _ = μ.real (badD n ∪ ⋃ j ∈ S, (bad1 j n ∪ bad2 j n ∪ bad3 j n)) := by
          simp [Measure.real, hpre0]
        _ ≤ μ.real (badD n) + μ.real (⋃ j ∈ S, (bad1 j n ∪ bad2 j n ∪ bad3 j n)) :=
          measureReal_union_le _ _
        _ ≤ μ.real (badD n) + ∑ j ∈ S, μ.real (bad1 j n ∪ bad2 j n ∪ bad3 j n) := by
          gcongr
          exact measureReal_biUnion_finset_le S _
        _ ≤ badSum n := by
          dsimp [badSum]
          gcongr with j _
          exact (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    linarith
  -- Pick one outcome `v ∈ B_n` where `condDistrib_good` holds
  have hex_v : ∃ v ∈ B_n,
      (∀ x : E, ∀ k : Fin 3, (pKernel ω₀ v).real {η : AvoidSpace | η.val x = k} = v x k) ∧
      (∀ x y : E, x ≠ y → ∀ k l : Fin 3,
        (pKernel ω₀ v).real {η : AvoidSpace | η.val x = k ∧ η.val y = l} = v x k * v y l) := by
    by_contra hnone
    have hsub_null : B_n ⊆ {v | ¬ ((∀ x : E, ∀ k : Fin 3,
        (pKernel ω₀ v).real {η : AvoidSpace | η.val x = k} = v x k) ∧
        (∀ x y : E, x ≠ y → ∀ k l : Fin 3,
          (pKernel ω₀ v).real {η : AvoidSpace | η.val x = k ∧ η.val y = l} = v x k * v y l))} :=
      fun v hv hgood => hnone ⟨v, hv, hgood⟩
    have hzero : (pLaw ω₀) B_n = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (condDistrib_good ω₀))
    exact hBn_pos.ne' hzero
  obtain ⟨v, hvB, hmarg, hindep⟩ := hex_v
  -- Apply `Graham.separate` under the probability measure `pKernel ω₀ v`
  let ev (z : ℂ) : Set AvoidSpace :=
    if hz : z ∈ E then {η : AvoidSpace | η.val ⟨z, hz⟩ = i} else ∅
  have hev_meas (z : ℂ) : MeasurableSet (ev z) := by
    dsimp [ev]
    split_ifs with hz
    · exact (measurableSet_singleton i).preimage
        ((continuous_apply (⟨z, hz⟩ : E)).comp continuous_subtype_val).measurable
    · exact MeasurableSet.empty
  have hev_marg (z : ℂ) (hz : z ∈ E) : (pKernel ω₀ v).real (ev z) = v ⟨z, hz⟩ i := by
    simp only [ev, hz, ↓reduceDIte]
    exact hmarg ⟨z, hz⟩ i
  have hev_pair {z₁ z₂ : ℂ} (h1 : z₁ ∈ E) (h2 : z₂ ∈ E) (hne : z₁ ≠ z₂) :
      (pKernel ω₀ v).real (ev z₁ ∩ ev z₂) = v ⟨z₁, h1⟩ i * v ⟨z₂, h2⟩ i := by
    simp only [ev, h1, h2, ↓reduceDIte]
    have hneE : (⟨z₁, h1⟩ : E) ≠ ⟨z₂, h2⟩ := fun h => hne (congrArg Subtype.val h)
    exact hindep ⟨z₁, h1⟩ ⟨z₂, h2⟩ hneE i i
  have hv0 : v 0 i = 1 / 2 := hvB.1
  have hvd : v ⟨site d n, hdE⟩ i = 1 / 2 := by
    have := hvB.2.2.2.1
    simpa only [toE, hdE, ↓reduceDIte] using this
  obtain ⟨b, hb_sep, hb_eq⟩ := Graham.separate (μ := pKernel ω₀ v) S ev hev_meas 0 (site d n)
    (by rw [hev_marg 0 E.zero_mem]; exact hv0)
    (by rw [hev_pair E.zero_mem hdE hdne.symm]; change v 0 i * v ⟨site d n, hdE⟩ i = 1 / 4; rw [hv0, hvd]; norm_num)
    (fun j => site j.1 n)
    (fun j => site j.1 n + turn j.2 n)
    (fun j => site j.1 n + (w : ℂ) * turn j.2 n)
    (by
      intro j hjS
      obtain ⟨hxE, htE, htn⟩ := hSin j hjS
      have hyE : site j.1 n + turn j.2 n ∈ E := E.add_mem hxE htE
      have hzE : site j.1 n + (w : ℂ) * turn j.2 n ∈ E := E.add_mem hxE (E.mul_mem w.property htE)
      obtain ⟨hv1, hv2, hv3⟩ := hvB.2.2.2.2 j hjS
      have hmx : v ⟨site j.1 n, hxE⟩ i = 1 / 2 := by simpa only [toE, hxE, ↓reduceDIte] using hv1
      have hmy : v ⟨site j.1 n + turn j.2 n, hyE⟩ i = 1 / 2 := by
        simpa only [toE, hyE, ↓reduceDIte] using hv2
      have hmz : v ⟨site j.1 n + (w : ℂ) * turn j.2 n, hzE⟩ i = 1 / 2 := by
        simpa only [toE, hzE, ↓reduceDIte] using hv3
      have ht_ne0 : turn j.2 n ≠ 0 := norm_ne_zero_iff.mp (by rw [htn]; norm_num)
      have hxy_ne : site j.1 n ≠ site j.1 n + turn j.2 n := by
        intro h; exact ht_ne0 (by linear_combination -h)
      have hxz_ne : site j.1 n ≠ site j.1 n + (w : ℂ) * turn j.2 n := by
        intro h; exact mul_ne_zero hw0 ht_ne0 (by linear_combination -h)
      have hyz_ne : site j.1 n + turn j.2 n ≠ site j.1 n + (w : ℂ) * turn j.2 n := by
        intro h
        have : ((w : ℂ) - 1) * turn j.2 n = 0 := by linear_combination -h
        exact mul_ne_zero (sub_ne_zero.mpr hw1) ht_ne0 this
      refine ⟨by rw [hev_marg _ hxE, hmx], by rw [hev_marg _ hyE, hmy], by rw [hev_marg _ hzE, hmz],
        by rw [hev_pair hxE hyE hxy_ne, hmx, hmy]; norm_num,
        by rw [hev_pair hxE hzE hxz_ne, hmx, hmz]; norm_num,
        by rw [hev_pair hyE hzE hyz_ne, hmy, hmz]; norm_num, ?_⟩
      intro η hηx hηy hηz
      simp only [ev, hxE, hyE, hzE, ↓reduceDIte, Set.mem_ofPred_eq] at hηx hηy hηz
      let tK : K := ⟨⟨turn j.2 n, mem_sphere_zero_iff_norm.mpr htn⟩, htE⟩
      have h1 : η.val ⟨site j.1 n, hxE⟩ = η.val (⟨site j.1 n, hxE⟩ + kCoeff tK) :=
        hηx.trans hηy.symm
      have h2 : η.val ⟨site j.1 n, hxE⟩ = η.val (⟨site j.1 n, hxE⟩ + w * kCoeff tK) :=
        hηx.trans hηz.symm
      exact η.property ⟨site j.1 n, hxE⟩ tK w hw h1 h2)
  exact hb_sep (hpatch b hb_eq)

/-- Simultaneous exclusion of `(1/2, 1/2, 1/2)` marginals on every `(1, H, √(1+H²))` triangle
in `E` (both orientations), up to a single `pLaw`-null set. -/
theorem half_excluded_ae (hh : 1 < HeightParam.val) :
    ∀ᵐ v ∂pLaw ω₀,
      ∀ (a s : E), ‖(s : ℂ)‖ = 1 → ∀ w : E, (w = zH ∨ w = -zH) → ∀ i : Fin 3,
        v a i = 1 / 2 → v (a + s) i = 1 / 2 → v (a + w * s) i ≠ 1 / 2 := by
  let μ := avoidMeasure ω₀
  have hsingle (a : E) (t : K) (w : E) (hw : w = zH ∨ w = -zH) (i : Fin 3) :
      ∀ᵐ v ∂pLaw ω₀, ¬ (v a i = 1 / 2 ∧ v (a + kCoeff t) i = 1 / 2 ∧ v (a + w * kCoeff t) i = 1 / 2) := by
    let S_v : Set (E → Fin 3 → ℝ) :=
      {v | v a i = 1 / 2 ∧ v (a + kCoeff t) i = 1 / 2 ∧ v (a + w * kCoeff t) i = 1 / 2}
    have hSm : MeasurableSet S_v :=
      ((measurableSet_singleton (1 / 2 : ℝ)).preimage ((measurable_pi_apply i).comp (measurable_pi_apply a))).inter
      (((measurableSet_singleton (1 / 2 : ℝ)).preimage ((measurable_pi_apply i).comp (measurable_pi_apply (a + kCoeff t)))).inter
       ((measurableSet_singleton (1 / 2 : ℝ)).preimage ((measurable_pi_apply i).comp (measurable_pi_apply (a + w * kCoeff t)))))
    rw [ae_iff]
    simp only [not_not]
    change (pLaw ω₀) S_v = 0
    rw [Measure.map_apply (measurable_pMap ω₀) hSm]
    -- Transport back to `(0, 1, w)` via `rotate t ∘ trans a`
    let T : AvoidSpace → AvoidSpace := fun η => rotate t (trans a η)
    have hT_mp : MeasurePreserving T μ μ :=
      (rotate_preserving ω₀ t).comp (trans_preserving ω₀ a)
    have hT_ae (z : E) : ∀ᵐ η ∂μ, pMap ω₀ (T η) z i = pMap ω₀ η (a + kCoeff t * z) i := by
      have h1 := (trans_preserving ω₀ a).quasiMeasurePreserving.ae (pMap_rotate_ae ω₀ t z i)
      have h2 := pMap_trans_ae ω₀ a (kCoeff t * z) i
      filter_upwards [h1, h2] with η e1 e2
      change pMap ω₀ (rotate t (trans a η)) z i = _
      rw [e1, e2]; congr 1; ring
    have hae_set : (pMap ω₀ ⁻¹' S_v) =ᵐ[μ]
        (T ⁻¹' {η | pMap ω₀ η 0 i = 1 / 2 ∧ pMap ω₀ η 1 i = 1 / 2 ∧ pMap ω₀ η w i = 1 / 2}) := by
      filter_upwards [hT_ae 0, hT_ae 1, hT_ae w] with η e0 e1 ew
      apply propext
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_v, e0, e1, ew, mul_zero, add_zero, mul_one,
        mul_comm (kCoeff t) w]
    rw [measure_congr hae_set, hT_mp.measure_preimage]
    · have h0 := half_triple_prob_zero ω₀ hh hw i
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
    · exact (((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pMap_apply ω₀ 0 i)).inter
        (((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pMap_apply ω₀ 1 i)).inter
         ((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pMap_apply ω₀ w i)))).nullMeasurableSet
  have hall : ∀ᵐ v ∂pLaw ω₀, ∀ (a : E) (t : K) (i : Fin 3),
      (¬ (v a i = 1 / 2 ∧ v (a + kCoeff t) i = 1 / 2 ∧ v (a + zH * kCoeff t) i = 1 / 2)) ∧
      (¬ (v a i = 1 / 2 ∧ v (a + kCoeff t) i = 1 / 2 ∧ v (a + (-zH) * kCoeff t) i = 1 / 2)) :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun t => ae_all_iff.mpr fun i =>
      (hsingle a t zH (.inl rfl) i).and (hsingle a t (-zH) (.inr rfl) i)
  filter_upwards [hall] with v hv a s hs w hw i h1 h2 h3
  let t : K := ⟨⟨(s : ℂ), mem_sphere_zero_iff_norm.mpr hs⟩, s.property⟩
  have hts : kCoeff t = s := Subtype.ext rfl
  rw [← hts] at h2 h3
  rcases hw with rfl | rfl
  · exact (hv a t i).1 ⟨h1, h2, h3⟩
  · exact (hv a t i).2 ⟨h1, h2, h3⟩

#print axioms half_triple_prob_zero
#print axioms half_excluded_ae

end ParityExclusion
end Graham.Transfer.Parity
