import SliceSum
import ExactMass

/-! A bound on the atom at any level that can be billed.
No regularity is assumed at the clipping points. -/
namespace Traffic.V2.LevelWeights
noncomputable section

variable {s : Params} {P : Law ℕ}

theorem Box.valid (h : Box s P) {a : ℕ} (ha : P.live a) : 1 ≤ a ∧ a ≤ s.L := by
  refine ⟨Nat.pos_of_ne_zero ?_, h.le ha.1⟩
  intro eq
  have hi := ha.2
  rw [eq, h.zero] at hi
  exact lt_irrefl _ hi

def Params.density (s : Params) := 4 * s.γ / s.ξ

theorem Params.density_nn (s : Params) : 0 ≤ s.density :=
  div_nonneg (mul_nonneg (by norm_num) s.hg.le) s.hx.le

theorem Cell.paid_mass {μ : ℕ → ℝ} (h : Cell s μ) (hmesh : s.ν ≤ s.τ / (s.ξ / 2))
    (a : ℕ) (ha : s.Paid a) : μ a ≤ s.density * s.τ := by
  obtain ⟨t, _, ht⟩ := h.clock
  have h₁ := s.interior ha
  rw [(ht a (le_trans (by decide) h₁.1) h₁.2).2.1]
  refine (ExactMass.mass_le s.hg s.hk s.hn s.ht (half_pos s.hx) ha.1 hmesh).trans ?_
  unfold Params.density
  exact le_of_eq (by ring)

end
end Traffic.V2.LevelWeights

#print axioms Traffic.V2.LevelWeights.Box.valid
#print axioms Traffic.V2.LevelWeights.Cell.paid_mass
