import Mathlib

/-! Online scheduling of unit intervals on one machine: the model. -/

open MeasureTheory
namespace IntervalScheduling
noncomputable section

/-- A job has a release time and a weight. It has to start at its release time and then runs
for one unit of time. -/
abbrev Job := ℝ × ℝ
abbrev Job.release (a : Job) : ℝ := a.1
abbrev Job.weight (a : Job) : ℝ := a.2

/-- An input is a finite list of jobs in order of release. -/
def Input (h : List Job) : Prop :=
  h.Pairwise (fun a b => a.release ≤ b.release) ∧ ∀ a ∈ h, 0 ≤ a.release ∧ 0 ≤ a.weight

/-- An input whose jobs have distinct release times. -/
def Distinct (h : List Job) : Prop :=
  Input h ∧ h.Pairwise (fun a b => a.release < b.release)

def release (h : List Job) (i : ℕ) : ℝ := (h[i]?.map Job.release).getD 0
def weight (h : List Job) (i : ℕ) : ℝ := (h[i]?.map Job.weight).getD 0

/-- The jobs with indices in `I` can all be completed by one machine. -/
def Schedule (h : List Job) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, i < h.length) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → release h i + 1 ≤ release h j

/-- A deterministic online algorithm is given the list of the jobs released so far. It answers
whether to start the last of them, aborting the job that is running, if any. -/
abbrev Algorithm := List Job → Prop

/-- Job `i` is started, and no other job is started before it ends. -/
def Completes (A : Algorithm) (h : List Job) (i : ℕ) : Prop :=
  i < h.length ∧ A (h.take (i+1)) ∧
    ∀ j < h.length, i < j → release h j < release h i + 1 → ¬ A (h.take (j+1))

open Classical in
/-- Total weight of the completed jobs. -/
def value (A : Algorithm) (h : List Job) : ℝ :=
  ∑ i ∈ Finset.range h.length, if Completes A h i then weight h i else 0

/-- Some randomized algorithm, that is, a random deterministic one, has on every input in the
class `P` an expected value of at least `1/c` times the weight of every schedule. -/
def Competitive (P : List Job → Prop) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Ω → Algorithm),
    IsProbabilityMeasure μ ∧ (∀ h, MeasurableSet {ω | A ω h}) ∧
    ∀ h, P h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∫ ω, value (A ω) h ∂μ

/-- The best competitive ratio of a randomized algorithm. -/
def ratio : ℝ := sInf {c | Competitive Input c}

theorem Competitive.distinct {c : ℝ} (h : Competitive Input c) : Competitive Distinct c := by
  obtain ⟨Ω, i, μ, A, h1, h2, h3⟩ := h
  exact ⟨Ω, i, μ, A, h1, h2, fun h H => h3 h H.1⟩

end
end IntervalScheduling
