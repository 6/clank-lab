import Projector
import FiniteDR
import Sep

/-! A lower bound on Stump's actual projector image at m = 1. -/
noncomputable section
namespace Stump

@[instance_reducible] def groupEnumeration : Fintype (G4 zeta) :=
  @Fintype.ofFinite _ (groupFacts zeta zeta_root).1

/-- The range of the inverse-determinant weighted average on the diagonal
coinvariant ring for the specified group and primitive cube root. -/
def g4Component : Submodule ℂ (DR zeta) :=
  letI := groupEnumeration
  LinearMap.range (eDet zeta_root)

theorem component_eq : g4Component = detPart zeta := by
  let := groupEnumeration
  exact eDet_range zeta_root

theorem six_independent :
    ∃ w : Fin 6 → g4Component, LinearIndependent ℂ w := by
  rw [component_eq]
  exact independent zeta (sep zeta zeta_root)

theorem g4_lower : 5 < Module.finrank ℂ g4Component := by
  have := finiteDR zeta zeta_root
  rw [component_eq]
  exact lower zeta (sep zeta zeta_root)

#print axioms six_independent
#print axioms g4_lower
end Stump
