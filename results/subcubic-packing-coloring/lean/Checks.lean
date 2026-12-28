import SubcubicPacking.Main
import SubcubicPacking.PrintedTable
import SubcubicPacking.Lemmas89

/-!
The main theorem against `Challenge.lean`, its axioms, and small checks of the definitions.
`lake build` fails if the theorem's type or its axioms change.
-/

namespace SubcubicPacking

/-- Every finite connected graph of maximum degree at most three other than the Petersen graph has a
`(1,2,2,2,2,2)`-packing coloring, given the published theorem of Kostochka and Yancey. -/
theorem main_theorem_checked.{u} (kostochka_yancey : KostochkaYanceyStatement) : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.maxDegree ≤ 3 → ¬ Nonempty (G ≃g petersen) →
      ∃ c : V → Fin 6, ∀ u v, u ≠ v → c u = c v → ((![1,2,2,2,2,2] : Fin 6 → ℕ) (c u) : ℕ∞) < G.edist u v :=
  packing_coloring kostochka_yancey

example : KostochkaYanceyStatement → MainStatement.{0} := packing_coloring

/-! The counts of a critical set form one of eighty rows. -/
example : Rows.rows.length = 80 := by decide

/-! Table 1 of the paper has 26 rows. `Patch.printed_fits` checks the printed colorings. -/
example : Patch.printed.length = 26 := by decide

/-! The Petersen graph has ten vertices, and each has three neighbors. -/

example : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by decide
example : ∀ v : {s : Finset (Fin 5) // s.card = 2}, (Finset.univ.filter fun w : {s : Finset (Fin 5) // s.card = 2} => Disjoint v.1 w.1).card = 3 := by
  decide +kernel

/-! A path with three vertices: the ends may share the first color but no other. -/

def path : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun a b => a.val + 1 = b.val

theorem path_ends : path.edist 0 2 ≤ 2 := by
  have a : path.Adj 0 1 := by simp [path]
  have b : path.Adj 1 2 := by simp [path]
  exact_mod_cast (SimpleGraph.Walk.cons a (.cons b .nil)).edist_le

example : ¬ IsPackingColoring path ![1,2,2,2,2,2] ![1,0,1] := fun h =>
  absurd (h 0 2 (by decide) rfl) (not_lt.mpr path_ends)

/-! The complete graph on six vertices is a 6-Ore graph with 15 edges, below the cited bound for the other
critical graphs, so the exception in the cited theorem is needed. -/

example : IsOre 6 (⊤ : SimpleGraph (Fin 6)) := .complete
example : ¬ (((6:ℚ) + 1) * (6 - 2) * 6 - max (2 * (6:ℚ) - 6) ((6:ℚ) ^ 2 - 5 * 6 + 2)) / (2 * ((6:ℚ) - 1)) ≤ 15 := by
  norm_num

end SubcubicPacking

/-! ### Axioms -/

/--
info: 'SubcubicPacking.main_theorem_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.main_theorem_checked

/--
info: 'SubcubicPacking.packing_coloring_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.packing_coloring_iff

/-- info: 'SubcubicPacking.petersen_not_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SubcubicPacking.petersen_not_packing
