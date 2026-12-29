import TriangleRule

/-!
Read the vertices of a path as w 0, …, w m. They are distinct elements
of S. The table t records crossings and R numbers each vertex's neighbors
in rotation order. Numbered bounds these ranks by |S|. Chart requires
the four-vertex sign test and excludes five prefixes on five vertices.
TriangleRule.chart supplies Chart from the geometric rules in the paper.

Path forbids crossings of nonadjacent edges. Loop requires m ≥ 2 and
also tests the edge from w m back to w 0. Each cap bounds m + 1.
Only the last bound assumes the theorem that every maximal plane subgraph
of each complete subdrawing on at least three vertices is spanning and
2-connected. The proof derives Augmentable from it in Lean.
-/
open TwoAnchors

variable {V : Type} (S : Finset V) {R : Ranks V} {t : Table V}
  (num : Numbered R S.card) (g : Chart R t) {c p : ℕ}

include num g

example (hc : 1 ≤ c) (hp : c ≤ p) (cap : CycleCap S t c) (top : PathCap S t p) :
    S.card ≤ 2^137 * c^3 * p :=
  tradeoff S num g hc hp cap top

example (hp : 1 ≤ p) (top : PathCap S t p) :
    S.card ≤ 2^137 * p^4 :=
  path_bound S num g hp top

example (ext : MaximalPlaneTheorem S t) (hc : 3 ≤ c) (cap : CycleCap S t c) :
    S.card ≤ 2^137 * c^5 :=
  cycle_bound S num g ext hc cap

/-- info: 'TwoAnchors.tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoAnchors.tradeoff

/-- info: 'TwoAnchors.path_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoAnchors.path_bound

/-- info: 'TwoAnchors.cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoAnchors.cycle_bound

/-- info: 'TwoAnchors.TriangleRule.chart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoAnchors.TriangleRule.chart

/-- info: 'TwoAnchors.TriangleRule.guarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoAnchors.TriangleRule.guarantees
