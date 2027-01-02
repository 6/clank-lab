import Main.ExitLaw
import Main.Assembly

/-! Charging the last crossing of each visit. -/
noncomputable section
namespace SixSeven
open NBody Set Filter MeasureTheory Binding
open scoped Topology ENNReal

theorem crossings_of_flight [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) {M T C : ℝ} {η : ℝ → ℝ} (hf : FlightBound hm M T C)
    (hc : ExitLaw hm C T η) : CrossingEstimate hm cutoff M T C η := by
  obtain ⟨G,ρ,D,hρ,hD,hg⟩ := hf
  obtain ⟨K,hK,hc⟩ := hc
  obtain ⟨L,hL,hl⟩ := cutoff_spec.lipschitz
  obtain ⟨c,hc',hs⟩ := slab_scales hm
  obtain ⟨A,hA,ha⟩ := exit_coeff hm hc'
  let R := A * (8*K)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨L*(1+R),fun v => max (ρ v) 0,D,by positivity,?_,hD,?_⟩
  · simpa using hρ.max (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [hg,hc,hs,eventually_ge_atTop 1] with v hg hc hs hv z hz hd r V τ q u hi h
  have ht (i : Fin r) : (V i).entry ≤ (V i).exit := by
    obtain ⟨_,⟨h₁,h₂⟩,_⟩ := (h.visits i).deep
    exact (h₁.trans h₂).le
  obtain ⟨B,hB,hb,hg'⟩ := budgets h.ordered ht
    (hg.2 z hz hd τ h.stop_mem q u hi h.regular)
  refine ⟨B,hB,hb,fun i => ?_⟩
  let p := ((V i).exit - (V i).entry) * slow n v + B i
  have hslow : 0 ≤ slow n v := by
    have := hs.positive
    have := s_pos n hs.positive
    unfold slow
    positivity
  have hp : 0 ≤ p := add_nonneg (mul_nonneg (sub_nonneg.mpr (ht i)) hslow) (hB i)
  have hH : 0 ≤ deltaH hm v q u (V i) := abs_nonneg _
  change gain hm cutoff v q u (V i) ≤ L*(1+R) *
    (deltaH hm v q u (V i) + ((V i).exit - (V i).entry) * slow n v + B i)
  rw [add_assoc]
  change _ ≤ L*(1+R) * (deltaH hm v q u (V i) + p)
  by_cases hn : 0 < gain hm cutoff v q u (V i)
  · obtain ⟨w,hw,hq,he,hi'⟩ := visit_gain hm hα hc' hs cutoff_spec hL.le hl (h.visits i) hn
    have hw' := crossing_cost hm hv hK (ht i) (hc V τ q u h i w hw hq he) hg.1 (hB i) (hg' i)
    have hb' : exitCost hm v c w (u (V i).exit) ≤ R * p :=
      (ha v hv w _).trans ((mul_le_mul_of_nonneg_left hw' hA.le).trans_eq (mul_assoc _ _ _).symm)
    rw [mul_assoc]
    refine hi'.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    nlinarith [mul_nonneg hr.le hH]
  · exact (le_of_not_gt hn).trans (by positivity)

end SixSeven
