import Reduction
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace KPR
open Filter Topology

/-- In coordinates centered at a point at small height, H is the holomorphic limit
on the translated horizontal line. The common center can absorb a polar term. -/
structure Profile (U : Pair) where
  z : ℕ → ℂ
  A : ℕ → ℝ
  H : ℂ → ℂ
  base : ℕ → ℂ
  pos : ∀ n, 0 < (z n).im
  small : Tendsto (fun n => (z n).im) atTop (𝓝 0)
  scale : ∀ n, 0 < A n
  growth : Tendsto (fun n => gap (z n).im / A n) atTop (𝓝 0)
  hol : AnalyticOnNhd ℂ H (Metric.ball 0 1)
  nonconst : ∃ u ∈ Metric.ball (0 : ℂ) 1, H u ≠ H 0
  limit : ∀ (t : ℝ) (w : ℕ → ℂ),
    (∀ᶠ n in atTop, Near (z n) (w n) t) →
    Tendsto (fun n => (w n - z n) / ((z n).im : ℂ)) atTop (𝓝 (t : ℂ)) →
    Tendsto (fun n => (U false (w n) - base n) / (A n : ℂ)) atTop (𝓝 (H t))

variable {U : Pair}

theorem Profile.horizontal (p : Profile U) : ∃ t : ℝ, p.H t ≠ p.H 0 := by
  by_contra! heq
  have hcast : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have hf : ∃ᶠ u in 𝓝[≠] (0 : ℂ), p.H u = p.H 0 :=
    hcast.frequently (Frequently.of_forall heq)
  obtain ⟨u, hu, hne⟩ := p.nonconst
  exact hne (p.hol.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => p.H 0) analyticOnNhd_const (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self zero_lt_one) hf hu)

theorem distance_bound {z w : ℂ} {t : ℝ} (hz : 0 < z.im) (h : Near z w t) :
    ‖(w - z) / (z.im : ℂ) - (t : ℂ)‖ ≤ Real.sqrt z.im := by
  have hn := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [div_sub' hn, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le,
    Real.sqrt_eq_rpow, show (1:ℝ)/2 = 3/2 - 1 by norm_num, Real.rpow_sub_one hz.ne']
  apply div_le_div_of_nonneg_right _ hz.le
  simpa [Near, sub_sub, Complex.ofReal_mul, mul_comm] using h

theorem Profile.separation (p : Profile U) : Separation U := by
  obtain ⟨t, ht⟩ := p.horizontal
  refine ⟨t, ?_⟩
  by_contra! fail
  obtain ⟨r, hr, bad⟩ := fail
  have small : ∀ᶠ n in atTop, (p.z n).im < r :=
    p.small.eventually_lt tendsto_const_nhds hr
  have witnesses : ∀ n, ∃ w, (p.z n).im < r →
      Near (p.z n) w t ∧ ‖U false (p.z n) - U false w‖ ≤ gap (p.z n).im := by
    intro n
    by_cases hn : (p.z n).im < r
    · obtain ⟨w,hw⟩ := bad (p.z n) (p.pos n) hn
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose w hw using witnesses
  have hs : Tendsto (fun n => Real.sqrt (p.z n).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp p.small
  have hwlim := p.limit t w (small.mono fun n hn => (hw n hn).1) (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (small.mono fun n hn => distance_bound (p.pos n) (hw n hn).1) hs))
  have hzlim := p.limit 0 p.z (Eventually.of_forall fun n => by
    simpa [Near] using (Real.rpow_pos_of_pos (p.pos n) ((3:ℝ)/2)).le) (by simp)
  have hsmall : Tendsto (fun n => ‖(U false (p.z n) - p.base n) / (p.A n : ℂ) -
        (U false (w n) - p.base n) / (p.A n : ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ p.growth
    filter_upwards [small] with n hn
    rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg (p.scale n).le]
    exact div_le_div_of_nonneg_right (hw n hn).2 (p.scale n).le
  have eq := tendsto_nhds_unique (hzlim.sub hwlim).norm hsmall
  apply ht
  simpa using (sub_eq_zero.mp (norm_eq_zero.mp eq)).symm

#print axioms Profile.separation
end KPR
