import PhaseRank

/-! Per-phase information for one road, before the pieces are joined. -/
namespace Traffic.LocalArc
open Set PhaseRank

def Local (m : ℕ) (c d : ℝ) (U V X : ℝ → ℝ) : Prop :=
  ∀ i : Fin m, let I := Icc (time m i.val) (time m (i.val+1));
    (∀ z ∈ I, V z ≤ U z + d ∧ X z = X (time m i.val)) ∨
    ((∀ z ∈ I, U z + d ≤ V z ∧ X z - c * V z =
      X (time m i.val) - c * V (time m i.val)) ∧
      ∃ k : ℝ, 0 ≤ k ∧ ∀ z ∈ I, X z - k * U z =
        X (time m i.val) - k * U (time m i.val))

end Traffic.LocalArc
