import Action

noncomputable section
namespace Stump
open MvPolynomial
variable {z : ℂ}

def includeX : R →ₐ[ℂ] P := aeval ![X 0, X 1]

theorem restrictX (g : Mat) :
    (diagonal g).comp includeX = includeX.comp (dual g) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [diagonal, includeX, dual, algebraMap_eq]

theorem restrictS (h : Root z) :
    (sAct z).comp includeX = includeX.comp (sx z) := by
  rw [← actS h, ← dualS h, restrictX]

theorem restrictT (h : Root z) :
    (tAct z).comp includeX = includeX.comp (tx z) := by
  rw [← actT h, ← dualT h, restrictX]

def HasDegrees (z : ℂ) (a b : ℕ) : Prop :=
  ∃ f g : R, f.IsHomogeneous a ∧ g.IsHomogeneous b ∧
    Function.Injective (aeval ![f,g] : R →ₐ[ℂ] R) ∧
    ∀ p : R, (∀ w ∈ G4 z, dual w p = p) ↔
      ∃ q : R, (aeval ![f,g] : R →ₐ[ℂ] R) q = p

theorem degrees_iff (h : Root z) : HasDegrees z 4 6 ↔ BasicDegrees z := by
  simp only [HasDegrees, BasicDegrees, dual_iff h]

#print axioms restrictS
#print axioms restrictT
#print axioms degrees_iff
end Stump
