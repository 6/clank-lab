import Et0l.Closure.Easy
import Et0l.Final
import Et0l.Geometry.Nilpotent

/-!
# Theorem 1.1 from Proposition 2.2

Section 4 of the paper. `AdmitsStatement` is Proposition 2.2, which these files do not prove. In
the first case it does not ask that the group is not virtually free, since this follows.
-/

namespace Et0l

/-- Proposition 2.2 of the paper. -/
def AdmitsStatement : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ →
    (OneEnded φ ∧ ¬ Group.IsVirtuallyNilpotent G) ∨ (¬ VirtuallyFree G ∧ NoOneEnded G) → HasTours φ

/-- Theorem 1.1 of the paper, from Proposition 2.2. -/
theorem main_of_admits (h : AdmitsStatement) : MainStatement := by
  intro G _ k φ hφ
  refine ⟨fun hG => ?_, fun hG => hG.isET0L φ⟩
  by_contra hfree
  by_cases hK : NoOneEnded G
  · exact treeArgument G k φ hφ (h G k φ hφ (.inr ⟨hfree, hK⟩)) hG
  · simp only [NoOneEnded, not_forall, not_not] at hK
    obtain ⟨K, m, σ, hσ, hK⟩ := hK
    have h1 : IsET0L (wordProblem σ) := hG.subgroup hφ K.subtype K.subtype_injective σ
    by_cases hn : Group.IsVirtuallyNilpotent K
    · obtain ⟨f, hf⟩ := Nilp.plane_of_oneEnded hσ hK hn
      exact not_isET0L_of_plane hσ f hf h1
    · exact treeArgument K m σ hσ (h K m σ hσ (.inl ⟨hK, hn⟩)) h1

end Et0l
