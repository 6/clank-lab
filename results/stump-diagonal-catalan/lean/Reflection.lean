import Action
import GroupProof

noncomputable section
namespace Stump
open Matrix

/-- The fixed subspace is a line. -/
def Reflection (g : Mat) : Prop :=
  IsUnit g ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
    ∀ v, g *ᵥ v = v ↔ ∃ c : ℂ, v = c • w

variable {z : ℂ}

theorem reflections (h : Root z) : Reflection (S z) ∧ Reflection (T z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num [Root] at h
  constructor
  · refine ⟨g4_isUnit z h _ (Submonoid.subset_closure (by simp)), ![1,1-z],
      fun he => by simpa using congrFun he 0, fun v => ?_⟩
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      have he := congrFun hv 0
      simp [S, mulVec, dotProduct, Fin.sum_univ_two] at he
      funext i
      fin_cases i <;> simp
      linear_combination he
    · rintro ⟨c,rfl⟩
      funext i
      fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · refine ⟨g4_isUnit z h _ (Submonoid.subset_closure (by simp)), ![z-1,z],
      fun he => hz (congrFun he 1), fun v => ?_⟩
    constructor
    · intro hv
      refine ⟨v 1 / z, ?_⟩
      have he := congrFun hv 1
      simp [T, mulVec, dotProduct, Fin.sum_univ_two] at he
      funext i
      fin_cases i <;> simp [div_mul_cancel₀ _ hz]
      field_simp
      linear_combination -he
    · rintro ⟨c,rfl⟩
      funext i
      fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_two]
      ring

/-- In dimension two a nonzero proper invariant subspace would be a common eigenline. -/
theorem no_eigenline (h : Root z) (v : Fin 2 → ℂ) (a b : ℂ)
    (hs : S z *ᵥ v = a • v) (ht : T z *ᵥ v = b • v) : v = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := groupFacts z h
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc))
  rw [mulVec_zero, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ht, hs,
    mulVec_smul, mulVec_smul, hs, ht, smul_comm b a, sub_self]

#print axioms reflections
#print axioms no_eigenline
end Stump
