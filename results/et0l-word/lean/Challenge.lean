import Et0l.Closure.Easy
import Et0l.Final
import Et0l.Plane.Main
import Et0l.Geometry.CaseB.Main
import Et0l.Geometry.Families.Main
import Et0l.Geometry.RoutingProof
import Et0l.Geometry.Edge.Main
import Et0l.Geometry.Assembly.Main
import Et0l.Geometry.JunctionA.Main
import Et0l.Reduction

/-!
# Groups whose word problem is not ET0L

Theorem 1.1 of the paper, from four published theorems. Then Theorem 3.1, Proposition C.1, and from
Section 4 one direction of Theorem 1.1, the passage to subgroups and the exclusion of `ℤ²`, which use
no theorem of others. The definitions are in `Et0l/Defs.lean` (ET0L
systems, word problems) and `Et0l/Tour.lean` (`HasTours`, Definition 2.1 of the paper). The last
part checks the axioms of the statements that take theorems of others as hypotheses. They are stated
in `Et0l/Geometry`, in `Families.lean`, `Routing.lean`, `Edge/Statement.lean`,
`CaseB.lean` and `Junction.lean`.
-/

open Et0l

/-- Theorem 1.1. A finitely generated group has an ET0L word problem if and only if it is virtually
free. The letters `Fin k` stand for a finite generating set closed under inverses. The four
hypotheses are published theorems, stated in the files named above: Theorem 11.1 of Breuillard,
Green and Tao, Theorem 8.1 of Georgakopoulos and Papasoglu, Theorem II.2.20 of Dicks and Dunwoody
in the form of Theorem 6 of Hamann, and Theorem 4.1 of Araújo and Silva. -/
theorem et0l_iff_virtuallyFree (hrushovski : Families.DoublingInput) (H : Routing.TwoPathsInput)
    (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput)
    (G : Type) [Group G] (k : ℕ) (φ : Fin k → G) (hφ : IsSymmGen φ) :
    IsET0L (wordProblem φ) ↔ VirtuallyFree G :=
  Assembly.main hrushovski H hT hB G k φ hφ

/-- info: 'et0l_iff_virtuallyFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms et0l_iff_virtuallyFree

/-- If a finitely generated group admits tours, its word problem is not ET0L. The letters
`Fin k` stand for a finite generating set closed under inverses. -/
theorem tours_exclude_et0l (G : Type) [Group G] (k : ℕ) (φ : Fin k → G)
    (hφ : IsSymmGen φ) (hT : HasTours φ) : ¬ IsET0L (wordProblem φ) :=
  treeArgument G k φ hφ hT

/-- info: 'tours_exclude_et0l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tours_exclude_et0l

/-- The word problem of `ℤ²` is not ET0L. The four letters stand for `x`, `x⁻¹`, `y`, `y⁻¹`.
`Multiplicative (ℤ × ℤ)` is the group `ℤ × ℤ` with addition written as multiplication. -/
theorem plane_not_et0l : ¬ IsET0L (wordProblem (fun c : Fin 4 =>
    (Multiplicative.ofAdd (![(1, 0), (-1, 0), (0, 1), (0, -1)] c) : Multiplicative (ℤ × ℤ)))) := by
  have h : (fun c : Fin 4 => (Multiplicative.ofAdd (![(1, 0), (-1, 0), (0, 1), (0, -1)] c) :
      Multiplicative (ℤ × ℤ))) = Plane.gen := by
    funext c; fin_cases c <;> rfl
  rw [h]; exact Plane.plane

/-- info: 'plane_not_et0l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plane_not_et0l

/-- One direction of Theorem 1.1. The letters are any finite list of elements. -/
theorem virtuallyFree_et0l (G : Type) [Group G] (h : VirtuallyFree G) (k : ℕ) (φ : Fin k → G) :
    IsET0L (wordProblem φ) :=
  h.isET0L φ

/-- info: 'virtuallyFree_et0l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms virtuallyFree_et0l

/-- An ET0L word problem passes to subgroups, here given by an injective homomorphism `f`, and to
every finite list of letters. -/
theorem et0l_subgroup (G K : Type) [Group G] [Group K] (k m : ℕ) (φ : Fin k → G)
    (hφ : IsSymmGen φ) (h : IsET0L (wordProblem φ)) (f : K →* G) (hf : Function.Injective f)
    (ψ : Fin m → K) : IsET0L (wordProblem ψ) :=
  h.subgroup hφ f hf ψ

/-- info: 'et0l_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms et0l_subgroup

/-- A group that contains a copy of `ℤ²` has no ET0L word problem. -/
theorem no_plane_subgroup (G : Type) [Group G] (k : ℕ) (φ : Fin k → G) (hφ : IsSymmGen φ)
    (f : Multiplicative (ℤ × ℤ) →* G) (hf : Function.Injective f) : ¬ IsET0L (wordProblem φ) :=
  not_isET0L_of_plane hφ f hf

/-- info: 'no_plane_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_plane_subgroup

/-- Theorem 1.1 from Proposition 2.2 (`AdmitsStatement`). -/
example : AdmitsStatement → MainStatement := main_of_admits

/-- info: 'Et0l.main_of_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_of_admits

/-- Proposition B.1, from Hrushovski's theorem as a hypothesis. The first part adds one family to
finitely many earlier ones, the second is (F3). -/
example : Families.DoublingInput → Families.StepStatement ∧ Families.FiniteStatement :=
  Families.propositionB1

/-- info: 'Et0l.Families.propositionB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Families.propositionB1

/-- Proposition E.2, from the theorem of Georgakopoulos and Papasoglu as a hypothesis. -/
example : Routing.TwoPathsInput → Routing.Statement := Routing.routing

/-- info: 'Et0l.Routing.routing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Routing.routing

/-- Appendix H, the two tracks of an edge, from the same theorem as a hypothesis. -/
example : Routing.TwoPathsInput → Edge.Statement := Edge.goal

/-- info: 'Et0l.Edge.goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Edge.goal

/-- Appendix I, the connections at a vertex in Case A. No theorem of others is assumed. -/
example : Junction.StatementA := JunctionA.statement

/-- info: 'Et0l.JunctionA.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JunctionA.statement

/-- Appendix J, the connections at a vertex in Case B, from the theorems of Dicks and Dunwoody and of
Araújo and Silva as hypotheses. -/
example : CaseB.TightCutsInput → CaseB.BottleneckInput → Junction.StatementB := Assembly.junctionB

/-- info: 'Et0l.Assembly.junctionB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Assembly.junctionB

/-- Appendix K: Proposition 2.2 from the four published theorems as hypotheses. -/
example : Families.DoublingInput → Routing.TwoPathsInput → CaseB.TightCutsInput →
    CaseB.BottleneckInput → AdmitsStatement := Assembly.admits

/-- info: 'Et0l.Assembly.admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Assembly.admits

/-- info: 'Et0l.CaseB.exists_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.exists_vertex

/-- info: 'Et0l.CaseB.stab_side'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.stab_side'

/-- Lemma F.3, from the theorem of Dicks and Dunwoody in the form of Hamann as a hypothesis. -/
example : CaseB.TightCutsInput → CaseB.TightCuts := CaseB.tightCuts

/-- info: 'Et0l.CaseB.tightCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.tightCuts

/-- Proposition F.5, from the theorems of Dicks and Dunwoody and of Araújo and Silva as hypotheses. -/
example : CaseB.TightCutsInput → CaseB.BottleneckInput → CaseB.ChainStatement := CaseB.chainStatement

/-- info: 'Et0l.CaseB.chainStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.chainStatement

/-- Lemma G.1, from the same two theorems. -/
example : CaseB.TightCutsInput → CaseB.BottleneckInput → CaseB.ExitStatement := CaseB.exitStatement

/-- info: 'Et0l.CaseB.exitStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.exitStatement

/-- Lemma G.2, from the theorem of Araújo and Silva. -/
example : CaseB.BottleneckInput → CaseB.LineStatement := CaseB.lineStatement

/-- info: 'Et0l.CaseB.lineStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaseB.lineStatement
