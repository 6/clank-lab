import Common.Basic
import NBody.Lifetime

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter

variable [Setting] {n : ℕ}

/-- Compact initial sets with a positive separation. The horizon need not be
the maximal existence time, and no extension to that time is presumed. -/
def Initial (n : ℕ) (M : ℝ) : Set (FullPhase (Fin n)) :=
  {z | ‖z‖ ≤ M ∧ Separated (1 / M) z.1}

def Ending (m : Fin n → ℝ) (M T : ℝ) : Set (FullPhase (Fin n)) :=
  {z | z ∈ Initial n M ∧ ¬ Reaches m z T}

lemma compact_initial (n : ℕ) (M : ℝ) : IsCompact (Initial n M) := by
  have hc : IsClosed {z : FullPhase (Fin n) | Separated (1 / M) z.1} := by
    simp only [Separated, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const
        (((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_fst)).norm
  simpa [Initial, Metric.closedBall, dist_zero_right, Set.ofPred_and] using
    (isCompact_closedBall (0 : FullPhase (Fin n)) M).inter_right hc

lemma initial_exhaust {z : FullPhase (Fin n)} (hz : Function.Injective z.1) :
    ∃ k : ℕ, 0 < k ∧ z ∈ Initial n k := by
  have he : ∀ᶠ k : ℕ in atTop, ∀ i j : Fin n, i ≠ j → 1 / (k : ℝ) ≤ ‖z.1 j - z.1 i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Ne.symm hij)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (1 / ‖z.1 j - z.1 i‖)), eventually_gt_atTop 0] with k hk hk'
    exact fun _ => ((div_lt_iff₀ (by exact_mod_cast hk' : (0:ℝ) < k)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hk)).le
  exact ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)).and he)).exists

end SixSeven
