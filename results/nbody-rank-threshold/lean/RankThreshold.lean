import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

open Filter MeasureTheory Set
noncomputable section
namespace RankThreshold

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Points (n d : ℕ) := Fin n → Vec d
abbrev State (n d : ℕ) := Points n d × Points n d

variable {n d : ℕ}

def Regular (z : State n d) : Prop := Function.Injective z.1

def force (m : Fin n → ℝ) (z : State n d) (i : Fin n) : Vec d :=
  ∑ j : Fin n, if i = j then 0 else
    (m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i)

def Solves (m : Fin n → ℝ) (x : ℝ → State n d) (t : ℝ) : Prop :=
  Regular (x t) ∧ HasDerivAt x ((x t).2, force m (x t)) t

def Global (m : Fin n → ℝ) (z : State n d) : Prop :=
  ∃ x : ℝ → State n d, x 0 = z ∧ ∀ t, Solves m x t

def FiniteEnd (m : Fin n → ℝ) (z : State n d) (x : ℝ → State n d) (T : ℝ) : Prop :=
  x 0 = z ∧ T ≠ 0 ∧ (∀ t ∈ uIcc 0 T \ {T}, Solves m x t) ∧
  ¬ ∃ y : ℝ → State n d, y 0 = z ∧ ∀ t ∈ uIcc 0 T, Solves m y t

def Collision (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∃ q : Points n d, ¬ Function.Injective q ∧
    Tendsto (fun t => (x t).1) (nhdsWithin T (uIcc 0 T \ {T})) (nhds q)

def center (m : Fin n → ℝ) (q : Points n d) : Vec d :=
  (∑ i, m i)⁻¹ • ∑ i, m i • q i

def angular (m : Fin n → ℝ) (z : State n d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ∑ i, m i * (((z.1 i - center m z.1) a) * z.2 i b -
    ((z.1 i - center m z.1) b) * z.2 i a)

def binding (m : Fin n → ℝ) (z : State n d) (i j : Fin n) : ℝ :=
  m i * m j / ‖z.1 i - z.1 j‖ -
    (m i * m j / (2 * (m i + m j))) * ‖z.2 i - z.2 j‖ ^ 2

def Capped (m : Fin n → ℝ) (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ uIcc 0 T \ {T}, ∀ i j, i ≠ j → binding m (x t) i j ≤ C

def Claim (d : ℕ) (m : Fin n → ℝ) : Prop :=
  ∀ᵐ z : State n d, Regular z → Global m z

structure Inputs (d : ℕ) (m : Fin n → ℝ) : Prop where
  continuation : ∀ z : State n d, Regular z → ¬ Global m z → ∃ x T, FiniteEnd m z x T
  generic : ∀ᵐ z : State n d, 2 * (n - 3) < (angular m z).rank
  growth : ∀ (z : State n d) x T, FiniteEnd m z x T →
    2 * (n - 3) < (angular m z).rank → Capped m x T
  endpoint : ∀ (z : State n d) x T, FiniteEnd m z x T →
    2 * (n - 3) < (angular m z).rank → Capped m x T → Collision x T
  collisionNull : ∀ᵐ z : State n d, ∀ x T, FiniteEnd m z x T → ¬ Collision x T

theorem main_of_inputs (m : Fin n → ℝ) (h : Inputs d m) : Claim d m := by
  filter_upwards [h.generic, h.collisionNull] with z hr hc
  intro hz
  by_contra hng
  obtain ⟨x, T, ht⟩ := h.continuation z hz hng
  exact hc x T ht (h.endpoint z x T ht hr (h.growth z x T ht hr))

#print axioms main_of_inputs
end RankThreshold
