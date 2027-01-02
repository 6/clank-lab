import Common.SingleO

namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 3072

/-- The two-edge estimate used in the ordinary case. -/
def JointOEstimate [Setting] {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (i j l : ι) (B : ℝ) (k : ℕ) : Prop :=
  (∀ a, 0 < m a) → Fintype.card ι = k + 2 → k + 1 ≤ Setting.d →
  (k = 2 ∨ k = 3) → i ≠ j → i ≠ l → j ≠ l → 0 < B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ W : ℝ in atTop, ∀ R₁ R₂ : ℝ,
      W ^ (-60 : ℝ) ≤ R₁ → W ^ (-60 : ℝ) ≤ R₂ →
        volume (mergedEdge m i j B W (2*W) (2*W) R₁ ∩
                mergedEdge m i l B W (2*W) (2*W) R₂) ≤
          ENNReal.ofReal (C * W ^ (0.01 : ℝ) * W ^ (k * (k - 1) + 2) * (R₁ * R₂) ^ k)

end SixSeven
