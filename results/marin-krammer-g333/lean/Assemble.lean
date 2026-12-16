import Lift
import Positivity
import Representation
import Moves
import Presentation
namespace Marin

theorem separation_of_local {G M V : Type} {m : Model G}
    {act : Factor → V → V} {ray : Factor → Row → V}
    (r : Representation m M V) (localData : Local m) (pos : Positive)
    (h : r.Checks act ray) (w : Word)
    (hw : r.mat (m.eval w) = r.one) : m.eval w = m.one := by
  have a : Inputs r.image (fun w => m.eval w = m.one) permitted
      m.normal act r.zero (chartOf ray) := {
    coverage := covers_of_moves (moves_of_local localData)
    determinant := fun _ _ _ e h₁ => h.det e h₁
    empty := by
      intro w e
      unfold Model.normal at e
      rw [m.power_zero,m.one_mul] at e
      exact e
    reduction := fun _ _ _ e h₁ v => h.reduce e h₁ v
    charts := charts_of_diagrams h.diagrams pos
    positive := pos }
  exact main_of_inputs a w hw

#print axioms separation_of_local

theorem separation {G M V : Type} {m : Model G}
    {act : Factor → V → V} {ray : Factor → Row → V}
    (r : Representation m M V) (presentation : Presented m)
    (h : r.Checks act ray) (w : Word)
    (hw : r.mat (m.eval w) = r.one) : m.eval w = m.one :=
  separation_of_local r (local_of_presented presentation) positive h w hw

#print axioms separation
end Marin
