import ConstantFree
import PowerCentral
namespace Challenge.Questions
open Width Width.Moments Matrix

/-- No use of Orbit or Small in the two negative answers. -/
theorem counterexamples (kb : PowerCentral.KBMR) (gen : Generic ℂ 10) (S : Spenko.Inputs 10) :
    (∃ (g : F) (T : MatrixN 10), ConstantFree g ∧ ¬ Identity 10 g ∧ ¬ Central 10 g ∧
      trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent g T r) ∧
    (∃ (f : F) (T : MatrixN 10), ConstantFree f ∧ ¬ CyclicIdentity 10 f ∧ ¬ Central 10 f ∧
      trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r) := by
  obtain ⟨g,w⟩ := (binary_iff gen).mp ((test_iff 10).mp (PowerCentral.ten kb))
  obtain ⟨f,T,i,c,z,t,b⟩ := question44 w (by decide) gen
  exact ⟨⟨f,T,(constantFree_iff (n:=10) (by decide) f).mpr z,i,c,t,b⟩,
    constantFree46 S w (by decide) gen⟩

theorem answers (I : PowerCentral.Inputs) (J : Inputs) :
    (∀ n, 2 ≤ n → freeBound n 4) ∧ freeExactWidth 10 4 ∧
    ∀ n, 2 ≤ n → ∀ f : F, ¬ CyclicIdentity n f → ¬ Central n f →
      ∀ T : MatrixN n, ∃ r, r ≤ 4 ∧ freeRepresent f T r := by
  obtain ⟨up,_,ten⟩ := PowerCentral.main_of_inputs I
  exact ⟨fun n h => (freeBound_iff_bound n 4).mpr (up n h),
    (freeExactWidth_iff_exactWidth 10 4).mpr ten,
    fun n h => question46_upper J h (up n h)⟩

#print axioms counterexamples
#print axioms answers
end Challenge.Questions
