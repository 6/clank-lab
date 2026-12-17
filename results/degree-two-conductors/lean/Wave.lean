import Reduction

namespace KPR
noncomputable section

def normalize (f : Pair) : Pair := fun i z => (Real.sqrt z.im : ℂ) * f i z
def invertLead (C : Phase) (f : Pair) (i : Bool) (z : ℂ) : ℂ :=
  C i (side z) / (-Complex.I * z) * f (!i) (-1 / z)

structure CompactEstimate (h : ℝ) (f : Pair) (C : Phase) : Prop where
  unit : ∀ i b, ‖C i b‖ = 1
  per : ∀ i z, f i (z+h) = f i z
  bound : ∀ B : ℝ, 1 ≤ B → ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
    ∀ (y : ℝ), 0 < y → y < r → ∀ (i : Bool) (z : ℂ), Safe B y z →
      ‖f i z - invertLead C f i z‖ ≤ A * y ^ ((-1:ℝ)/8) ∧
      ‖f (!i) (-1 / z)‖ ≤ A * y ^ ((-9:ℝ)/8)

def boundaryPhase (C : Phase) : Phase :=
  fun i b => C i b * (if b then Complex.I else -Complex.I)

end
end KPR
