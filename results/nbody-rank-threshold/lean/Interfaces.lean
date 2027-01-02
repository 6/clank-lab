import Growth
import Merge
import Conservation

noncomputable section
namespace RankThreshold
open Set

variable {n d : ℕ}

def Isolated (m : Fin n → ℝ) (z : State n d) (c : ℝ) : Prop :=
  ∀ i j k l : Fin n, i ≠ j → k ≠ l → (k,l) ≠ (i,j) → (k,l) ≠ (j,i) →
    c ≤ (max ‖z.1 i - z.1 j‖ ‖z.1 k - z.1 l‖)^2 * B m z

def KineticBounds (m : Fin n → ℝ) (z : State n d) (C : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → (∀ i j, i ≠ j → r ≤ ‖z.1 i - z.1 j‖) →
    Merge.kinetic m z.2 ≤ C * (1 + 1/r)) ∧
  (∀ i j, i ≠ j → ∀ R : ℝ, 0 < R →
    (∀ k l, k ≠ l → (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → R ≤ ‖z.1 k - z.1 l‖) →
    Merge.kinetic (Merge.masses m i j) (Merge.points m z.2 i j) ≤ C * (B m z + 1/R))

def OrbitIsolation (m : Fin n → ℝ) (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t ∈ uIcc 0 T \ {T}, Isolated m (x t) c

def OrbitKinetic (m : Fin n → ℝ) (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ∈ uIcc 0 T \ {T}, KineticBounds m (x t) C

def UniformDisplacement (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ uIcc 0 T \ {T}, ∀ t ∈ uIcc 0 T \ {T}, |s-t| < δ →
      ∀ i, ‖(x s).1 i - (x t).1 i‖ < ε
end RankThreshold
