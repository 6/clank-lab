import Lower
import FiniteWitness

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

def activeMeans (d : ℕ) : Set ℝ :=
  {r | ∃ p : ℝ≥0, (p : ℝ) = r ∧ ∀ᵐ A ∂law d p, Sustained A}

/-- Used on the tail where activeMeans is proved nonempty. -/
def critical (d : ℕ) : ℝ := sInf (activeMeans d)

theorem active_lb : (d:ℝ) ∈ lowerBounds (activeMeans d) := by
  rintro _ ⟨p,rfl,h⟩
  exact lower p h

theorem simultaneous (p : ℝ≥0) :
    (∀ᵐ A ∂law d p, Sustained A) ↔
      ∀ x k, ∀ᵐ A ∂law d p, ∃ t R, ∀ r ≥ R, k ≤ sink A r t x := by
  simp only [sink_iff,ae_all_iff]

def rate (ε : ℝ≥0) (d : ℕ) : ℝ≥0 := (1+ε)*d

def Upper : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ε < 1/4 → ∀ᶠ d : ℕ in atTop,
    ∀ᵐ A ∂law d (rate ε d), Nonempty (Inputs A)

theorem bracket (p : ℝ≥0) (h : ∀ᵐ A ∂law d p, Nonempty (Inputs A)) :
    (activeMeans d).Nonempty ∧ (d:ℝ) ≤ critical d ∧ critical d ≤ p := by
  have hm : (p:ℝ) ∈ activeMeans d := by
    refine ⟨p,rfl,?_⟩
    filter_upwards [h] with A ha
    exact main_of_inputs ha.some
  exact ⟨⟨_,hm⟩,le_csInf ⟨_,hm⟩ active_lb,csInf_le ⟨_,active_lb⟩ hm⟩

theorem limit_of_upper (h : Upper) :
    (∀ᶠ d in atTop, (activeMeans d).Nonempty) ∧
    Tendsto (fun d : ℕ => critical d / d) atTop (𝓝 1) := by
  constructor
  · filter_upwards [h (1/8) (by norm_num) (by norm_num)] with d hd
    exact (bracket _ hd).1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ≥0 := ⟨min (δ/2) (1/8), by positivity⟩
  have e0 : 0 < ε := by change (0:ℝ) < min _ _; positivity
  have e4 : ε < 1/4 := by
    change (ε:ℝ) < ((1/4:ℝ≥0):ℝ)
    norm_num
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ed : (ε:ℝ) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  filter_upwards [h ε e0 e4,eventually_gt_atTop 0] with d hd hd0
  obtain ⟨_,lo,hi⟩ := bracket _ hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hl : 1 ≤ critical d / d := (le_div_iff₀ dp).mpr (by simpa)
  have hu : critical d / d ≤ 1 + (ε:ℝ) := by
    apply (div_le_iff₀ dp).mpr
    simpa [rate] using hi
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

#print axioms simultaneous
#print axioms limit_of_upper
end
end Sandpile.Lattice
