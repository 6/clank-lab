import RealizeThin

/-! A state is its predicate of occupied vertices. A board is an adjacency
relation. `Good` requires irreflexivity, symmetry and a walk between each pair.
Product neighbors agree in one coordinate and are adjacent in the other.
A jump uses distinct sites a,b,c along edges ab,bc with a,b occupied and c
vacant. Afterwards c is occupied, a,b are vacant and all other sites retain
their occupancy. A trace is a finite list of successive states, including
its initial and final states. The definitions are in Reduction. -/

namespace PegProduct

/-- From each single vacancy, a finite sequence of legal jumps ends at a singleton.
The two arguments describe the geometric constructions in the paper. -/
theorem freelySolvableProducts (spanning : SpanningGeometry) (pump : PumpGeometry)
    (g h : Nat) (hg : 2 ≤ g) (hh : 2 ≤ h)
    (G : Board (Fin g)) (H : Board (Fin h)) (goodG : Good G) (goodH : Good H)
    (x : Fin g × Fin h) :
    ∃ y states, Trace (product G H) (fun v => v ≠ x) states (fun v => v = y) :=
  conjecture_of_spanning_and_pump spanning pump g h hg hh G H goodG goodH x

example : (star 2).adj 0 1 := by
  unfold star
  decide
example : ¬ (star 2).adj 1 2 := by
  unfold star
  decide

/-- info: 'PegProduct.freelySolvableProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freelySolvableProducts

end PegProduct
