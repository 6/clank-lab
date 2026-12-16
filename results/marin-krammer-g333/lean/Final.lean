import Group
import Assemble
namespace Marin

/-- Matrix separation in the Corran–Picantin quotient. See Application.md
    for the exact rational-function model and finite certificates. -/
theorem faithful {M V : Type} {act : Factor → V → V} {ray : Factor → Row → V}
    (r : Representation braid M V) (h : r.Checks act ray) (w : Word)
    (hw : r.mat (braid.eval w) = r.one) : braid.eval w = braid.one :=
  separation r braid_presented h w hw

#print axioms positive
#print axioms local_of_presented
#print axioms covers_of_moves
#print axioms main_of_inputs
#print axioms separation
#print axioms braid_presented
#print axioms faithful
end Marin
