import Flight.ShellSpeed
import Flight.Occupation

/-! # Vanishing occupation of crossings of small isolated triple shells -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)


lemma upper_positive : 0 < d.upper hm :=
  add_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (d.mx hm).μ_pos))
    (one_div_pos.mpr (Real.sqrt_pos.mpr (d.my hm).μ_pos))

def shrink (R H ξ : ℝ) (z : FullPhase (Fin n)) :=
  ENNReal.ofReal (d.upper hm * momentumCap d hm H / ξ) *
    {y | ShellState d hm R H (momentumCap d hm H) (d.upper hm * (2*ξ)) y}.indicator
      (fun y => ENNReal.ofReal (‖d.x y.1‖ ^ (-(1/2:ℝ)))) z

lemma shrink_measurable (R H ξ : ℝ) : Measurable (shrink d hm R H ξ) := by
  unfold shrink
  refine measurable_const.mul (Measurable.indicator ?_ (measurable_shell d hm _ _ _ _))
  unfold Triple.x
  fun_prop

variable {R H : ℝ}

lemma shrink_vanishes (hR : 0 ≤ R) (hH : 0 ≤ H) :
    Tendsto (fun ξ => ∫⁻ z, shrink d hm R H ξ z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := phase_shell d hm hR hH (cap_nonneg d hm H) (show (1/2:ℝ) < 1 by norm_num)
  let U := d.upper hm
  let K := U * momentumCap d hm H
  have hU : 0 < U := upper_positive d hm
  have hK : 0 ≤ K := mul_nonneg hU.le (cap_nonneg d hm H)
  let f := fun ξ : ℝ => K * (U * 2) * Real.sqrt (U * (2*ξ))
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [show f 0 = 0 by simp [f]] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have he : Tendsto (fun ξ => C * ENNReal.ofReal (f ξ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hlim) (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) ?_
  have ha : ∀ᶠ ξ : ℝ in 𝓝[>] (0:ℝ), U * (2*ξ) < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show Continuous (fun ξ : ℝ => U * (2*ξ)) by fun_prop).continuousAt
        (gt_mem_nhds (by simp : U * (2*(0:ℝ)) < 1)))
  filter_upwards [ha,self_mem_nhdsWithin] with ξ hξ hx
  change 0 < ξ at hx
  let r := U * (2*ξ)
  have hr : 0 ≤ r := by unfold r; positivity
  unfold shrink
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator
    (measurable_shell d hm _ _ _ _)]
  refine (mul_le_mul_right (h r hr _ (measurable_shell d hm _ _ _ _) (fun _ hz => hz)) _).trans ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (div_nonneg hK hx.le)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have hd := Setting.two_le
  have hl := pow_le_of_le_one hr hξ.le (show Setting.d ≠ 0 by omega)
  rw [show (1-(1/2:ℝ)) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
    (Real.sqrt_nonneg _)) (div_nonneg hK hx.le)).trans_eq ?_
  change K / ξ * (U * (2*ξ) * _) = _
  unfold f r
  field_simp

local instance : Fintype (Triple n) := Fintype.ofFinite _

def shrinkRate (R H ξ : ℝ) (z : FullPhase (Fin n)) :=
  ∑ w : Triple n, shrink w hm R H ξ z

lemma shrinkRate_measurable (R H ξ : ℝ) : Measurable (shrinkRate hm R H ξ) :=
  Finset.measurable_fun_sum _ fun i _ => shrink_measurable i hm R H ξ

theorem shrinkRate_vanishes (hR : 0 ≤ R) (hH : 0 ≤ H) :
    Tendsto (fun ξ => ∫⁻ z, shrinkRate hm R H ξ z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp only [shrinkRate,lintegral_finsetSum _ (fun i _ => shrink_measurable i hm R H _)]
  simpa using tendsto_finsetSum Finset.univ (fun w _ => shrink_vanishes w hm hR hH)

lemma shrinkRate_ge {q u : Config (Fin n)} {ξ : ℝ} (hξ : 0 < ξ)
    (hp : 0 < d.S hm q)
    (hs : ShellState d hm R H (momentumCap d hm H) (d.upper hm * (2*ξ)) (q,u)) :
    ENNReal.ofReal (|radial d hm q u / d.S hm q| / ξ) ≤ shrinkRate hm R H ξ (q,u) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun w => shrink w hm R H ξ (q,u))
    (fun _ _ => zero_le) (Finset.mem_univ d))
  unfold shrink
  rw [indicator_of_mem (show (q,u) ∈ {y | ShellState d hm R H _ _ y} from hs),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (upper_positive d hm).le (cap_nonneg d hm H)) hξ.le),
    div_mul_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (radial_bound d hm hp hs) hξ.le)

end SixSeven.Flight
