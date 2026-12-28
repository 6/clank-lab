import Rates
import Repetition

/-! Corollary 3. Compare the first unit of an equilibrium with continuing
input to the infimum over coordinated schedules on the same network. -/
namespace Routing
open Traffic MeasureTheory Set Filter Topology
noncomputable section

/-- Deliver one unit by T. The departure rate can vary up to the same
limit as in equilibrium. Internal balance holds almost everywhere and the
source has sent exactly one unit by T, with no further departures. -/
def coordinated (G : Network) (T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ (A B a b : G.Curves) (S s : ℝ → ℝ),
    queues G A B ∧ edgeRates G A B a b ∧
    integrates s S ∧ (∀ t, s t ≤ G.rate) ∧ S T = 1 ∧ (∀ t, T ≤ t → S t = 1) ∧
    (∀ v, v ≠ G.dst → ∀ᵐ t : ℝ, 0 ≤ t →
      balance G a b v t = if v = G.src then s t else 0) ∧
    (∑ e, if G.head e = G.dst then B e T else 0) = 1

def optimum (G : Network) : ℝ := sInf {T | coordinated G T}

variable {G : Network} {T : ℝ}

theorem to_coordinated (h : feasible G T) : coordinated G T := by
  obtain ⟨hT, A, B, S, hq, hzero, hs, hT', hlate, hbal, ht⟩ := h
  obtain ⟨a, b, he, _, hd⟩ := realize hq
  obtain ⟨s, hi, hle, hds⟩ := source_rate G.ratePos.le hzero hs
  refine ⟨hT, A, B, a, b, S, s, hq, he, hi, hle, hT', hlate, ?_, ht⟩
  intro v hv
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hd v, hds, hn] with t hD hS hnt h0
  have hp := h0.lt_of_ne hnt.symm
  apply (hD hp).unique
  split_ifs with hsrc
  · apply (hS hp).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds hp] with x hx
    exact (hbal x hx v hv).trans (ite_eq_left hsrc)
  · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds hp] with x hx
    exact (hbal x hx v hv).trans (ite_eq_right hsrc)

theorem optimal_bounds (h : coordinated G T) : 0 < optimum G ∧ optimum G ≤ T := by
  have lower : ∀ t ∈ {t | coordinated G t}, 1 / G.rate ≤ t := by
    rintro t ⟨ht, A, B, a, b, S, s, _, _, hi, hu, hstop, _⟩
    obtain ⟨hint, he⟩ := hi.2 t ht
    have hle := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const
      (fun x _ => hu x)
    rw [he, hstop, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact (div_le_iff₀ G.ratePos).mpr hle
  exact ⟨(one_div_pos.mpr G.ratePos).trans_le (le_csInf ⟨T, h⟩ lower),
    csInf_le (s := {t | coordinated G t}) ⟨_, lower⟩ h⟩

theorem ratio (K : ℝ) (hK : 0 < K) :
    ∃ (G : Network) (A B : G.Curves) (L : G.V → ℝ → ℝ) (a b : G.Curves),
      equilibrium G A B L a b ∧ (∃ T, coordinated G T) ∧
      0 < optimum G ∧ K < 1 / optimum G := by
  obtain ⟨G, H, _, hKH, hb, h⟩ := unbounded K hK
  obtain ⟨A, B, L, hc⟩ := h
  obtain ⟨a, b, he⟩ := rates G hc
  obtain ⟨T, hstep, hTH⟩ := faster hb
  have ht := to_coordinated hstep
  obtain ⟨hp, hu⟩ := optimal_bounds ht
  exact ⟨G, A, B, L, a, b, he, ⟨T, ht⟩, hp, (lt_div_iff₀ hp).mpr
    ((mul_lt_mul_of_pos_left (hu.trans_lt hTH) hK).trans hKH)⟩

/-- info: 'Routing.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Routing.ratio

end
end Routing
