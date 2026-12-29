import Et0l.Geometry.CaseB.Line
import Et0l.Geometry.CaseB.Exits

/-!
# Groups without one-ended subgroups: the result

Proposition F.5, Lemma G.1 and Lemma G.2.
-/

namespace Et0l.CaseB

theorem goal : Goal := fun hT hB =>
  ⟨chainStatement hT hB, exitStatement hT hB, lineStatement hB⟩

/-- info: 'Et0l.CaseB.goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goal

end Et0l.CaseB
