import Flight.Crossings
import NBody.Change
import Common.Visits

/-!
# Variation charged once over the visit intervals

A continuous upper bound on an individual visit can depend on its labels.
Only the dominating occupation rate must be common to all visits.
-/

noncomputable section
namespace SixSeven.Flight
open MeasureTheory Set NBody
open scoped ENNReal

variable {a b : ℝ} {f g : ℝ → ℝ} {G : ℝ → ℝ≥0∞}

lemma edist_le_charge (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ g t)
    (hG : ∀ t ∈ Ioc a b, ENNReal.ofReal (g t) ≤ G t) :
    edist (f b) (f a) ≤ ∫⁻ t in Ioc a b, G t := by
  rw [edist_eq_enorm_sub, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (change_le_integral hab hg hf)).trans ?_
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · exact setLIntegral_mono' measurableSet_Ioc hG
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨d, _, hd⟩ := hf t (Ioc_subset_Icc_self ht)
  exact (norm_nonneg d).trans hd

theorem variation_le_charge (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ g t)
    (hG : ∀ t ∈ Ioc a b, ENNReal.ofReal (g t) ≤ G t) :
    eVariationOn f (Icc a b) ≤ ∫⁻ t in Ioc a b, G t := by
  apply iSup_le
  rintro ⟨k,u,hu,hs⟩
  have hd : (Finset.range k : Set ℕ).PairwiseDisjoint fun i => Ioc (u i) (u (i+1)) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact Ioc_disjoint_Ioc_of_le (hu h)
    exact (Ioc_disjoint_Ioc_of_le (hu h)).symm
  calc
    _ ≤ ∑ i ∈ Finset.range k, ∫⁻ t in Ioc (u i) (u (i+1)), G t := by
      apply Finset.sum_le_sum
      intro i _
      have hsub := Icc_subset_Icc (hs i).1 (hs (i+1)).2
      exact edist_le_charge (hu (Nat.le_succ i)) (hg.mono hsub)
        (fun t ht => hf t (hsub ht))
        (fun t ht => hG t (Ioc_subset_Ioc (hs i).1 (hs (i+1)).2 ht))
    _ ≤ _ := by
      rw [← lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
      exact lintegral_mono_set <| iUnion₂_subset fun i _ =>
        Ioc_subset_Ioc (hs i).1 (hs (i+1)).2

variable [Setting] {n r : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {V : Fin r → Visit n} {v T : ℝ} {q u : ℝ → Config (Fin n)}

theorem visit_variation_le {cost : Fin r → ℝ → ℝ}
    (hd : (univ : Set (Fin r)).PairwiseDisjoint fun i => Ioc (V i).entry (V i).exit)
    (hr : ∀ i, 0 ≤ (V i).entry ∧ (V i).exit ≤ T)
    (hg : ∀ i, ContinuousOn (cost i) (Icc (V i).entry (V i).exit))
    (hf : ∀ i, ∀ t ∈ Icc (V i).entry (V i).exit, ∃ d,
      HasDerivAt (fun τ => (V i).triple.Hstar hm (q τ) (u τ) / v^2) d t ∧ ‖d‖ ≤ cost i t)
    (hG : ∀ i, ∀ t ∈ Ioc (V i).entry (V i).exit, ENNReal.ofReal (cost i t) ≤ G t) :
    (∑ i, eVariationOn (fun τ => (V i).triple.Hstar hm (q τ) (u τ) / v^2)
      (Icc (V i).entry (V i).exit)) ≤ ∫⁻ t in Icc 0 T, G t := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    variation_le_charge (hg i) (hf i) (hG i)).trans ?_
  exact sum_intervals_le G (by simpa using hd) (fun i _ => hr i)

end SixSeven.Flight
