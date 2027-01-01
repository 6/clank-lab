import Main.Global
import Main.Increase
import Binding.Cutoff

/-! Conditional low-dimensional assembly. In particular no flight estimate
or phase-volume estimate is inferred from the power arithmetic alone. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter Binding
open scoped Topology ENNReal

lemma decay (n : ℕ) (T C K L : ℝ) {δ η ρ : ℝ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (hp : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ v in atTop, max (δ v) 0 + K * (max (η v) 0 + T * slow n v + ρ v) +
      (2*C*L) * ((1 + T*v/s n v) * endpoint n v) < 1 := by
  have ht := ((hd.max (tendsto_const_nhds (x := (0:ℝ)))).add
    ((((he.max (tendsto_const_nhds (x := (0:ℝ)))).add
      ((slow_decay n).const_mul T)).add hp).const_mul K)).add
        ((endpoint_decay n T).const_mul (2*C*L))
  simp only [max_self, mul_zero, add_zero] at ht
  exact ht.eventually (gt_mem_nhds zero_lt_one)

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

theorem null_of_estimates {G : ℝ → ℝ} {M T : ℝ}
    (hv : VisitsEstimate hm M T)
    (hb : ∀ C : ℝ, 0 < C → Estimate hm G M T C)
    (hc : ∀ C : ℝ, 0 < C → ∀ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) →
      CrossingEstimate hm G M T C η) :
    volume (Ending m M T) = 0 := by
  obtain ⟨C,η,A,hC,hη,hA,ha⟩ := hv
  obtain ⟨L,δ,B,hL,hδ,hB,hb'⟩ := hb C hC
  obtain ⟨K,ρ,D,hK,hρ,hD,hd⟩ := hc C hC η hη
  have ht := (hA.add hB).add hD
  rw [zero_add, zero_add] at ht
  apply le_bot_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [ha,hb',hd,decay n T C K L hδ hη hρ,eventually_gt_atTop 0]
    with v hv hb hc hlt hp
  have hsub : Ending m M T ⊆ A v ∪ B v ∪ D v := by
    intro z hz
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨r,V,t,q,u,hi,hs⟩ := hv z hz h.1.1
    obtain ⟨b,hr⟩ := hb z hz h.1.2 V t (η v) q u hi hs
    obtain ⟨f,_,hf,hc'⟩ := hc z hz h.2 V t q u hi hs
    exact hlt.not_ge (total_increase hm hp hK hL hs hr hf hc')
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

end SixSeven

namespace SixSeven
open NBody MeasureTheory Filter Binding
open scoped Topology

/-- Remaining leaves of the conditional reduction. The middle dimensions
use Appendix E, independently of the three low-dimensional estimates. -/
structure Estimates : Prop where
  visits : ∀ [Setting] {n : ℕ}, α = 1 → Low n Setting.d →
    ∀ {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (M T : ℝ), 0 < M → 0 < T →
      VisitsEstimate hm M T
  binding : ∀ [Setting] {n : ℕ}, α = 1 → Low n Setting.d →
    ∀ {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (M T : ℝ), 0 < M → 0 < T →
      ∀ C : ℝ, 0 < C → Estimate hm cutoff M T C
  crossings : ∀ [Setting] {n : ℕ}, α = 1 → Low n Setting.d →
    ∀ {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (M T : ℝ), 0 < M → 0 < T →
      ∀ C : ℝ, 0 < C → ∀ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) →
        CrossingEstimate hm cutoff M T C η
  middle : ∀ [Setting], α = 1 → 6 ≤ Setting.d → Setting.d ≤ 9 →
    ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → LocalNull m

theorem main_of_estimates (H : Estimates) : Claim := by
  apply main_of_inputs
  refine ⟨?_, H.middle⟩
  intro _ _ hα hl m hm M T hM hT
  exact null_of_estimates hm (H.visits hα hl hm M T hM hT)
    (H.binding hα hl hm M T hM hT) (H.crossings hα hl hm M T hM hT)

end SixSeven
