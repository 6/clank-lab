import Result

open KST

example :
    (∃ D, Orientation D ∧ wiener D = 8160857) ∧
    (∃ D, Orientation D ∧ acyclic D ∧ wiener D = 8161011) ∧
    ∀ D, Orientation D → 8160857 ≤ wiener D ∧
      (wiener D = 8160857 → hasTriangle D) ∧
      (acyclic D → 8161011 ≤ wiener D) :=
  exact_minima

example :
    ¬ ∃ D, Orientation D ∧ acyclic D ∧ ∀ E, Orientation E → wiener D ≤ wiener E :=
  counterexample

/-- info: 'KST.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KST.cover

/-- info: 'KST.exact_minima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KST.exact_minima

/-- info: 'KST.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KST.counterexample

/-- info: 'KST.graph_connected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms KST.graph_connected

/-- info: 'KST.graph_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms KST.graph_ne

/-- info: 'KST.graph_order' does not depend on any axioms -/
#guard_msgs in
#print axioms KST.graph_order

/-- info: 'KST.arcCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KST.arcCount_eq
