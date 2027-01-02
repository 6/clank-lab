import Main.Stay

/-! Deterministic part of the last-crossing argument. No estimates on
exceptional sets or on the distribution of outgoing states enter here. -/
noncomputable section
namespace SixSeven.Last
open NBody Set Filter
open scoped ENNReal Topology

theorem exit_law [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) (hk : Kinematics hm) (C T : ℝ) {η : ℝ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) : ExitLaw hm C T η := by
  obtain ⟨c,hc,hs⟩ := slab_scales hm
  obtain ⟨K,hK,hk'⟩ := width hm c
  have hs' : ∀ᶠ v in atTop, ∀ w : Triple n, Scale hm w v c C :=
    eventually_all.mpr fun w => scales hm w C hc hs
  refine ⟨K,hK,?_⟩
  filter_upwards [hs',hη.eventually (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num))]
    with v hv hδ r V τ q u h i w hw _ he
  have hI := (ordered_intervals h.ordered (fun j => by
    obtain ⟨_,⟨ha,hb⟩,_⟩ := (h.visits j).deep
    exact (ha.trans hb).le)).1 i
  refine Segment.crossing hm (c := c)
    ⟨hα,hk,hv w,hk' w,hc,hK,h.regular.mono (Icc_subset_Icc hI.1 hI.2),
      h.visits i,hw,he,?_⟩
  intro t ht
  rw [← hw.energy_eq hm,← hw.energy_eq hm]
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/10)).mp
  refine le_trans ?_ (h.variation.trans (ENNReal.ofReal_le_ofReal hδ))
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin r =>
    eVariationOn (fun t => (V j).triple.Hstar hm (q t) (u t) / v^2)
      (Icc (V j).entry (V j).exit)) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [← Real.dist_eq,← edist_dist]
  exact eVariationOn.edist_le (fun t => (V i).triple.Hstar hm (q t) (u t) / v^2) ht (right_mem_Icc.mpr (ht.1.trans ht.2))

end SixSeven.Last
