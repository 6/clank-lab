import Paper

/-! Checks of the statement, small examples of the definitions, and the axioms used. -/

namespace UpwardBooks

/-- The statement in full, with no abbreviation. -/
example : ∀ p : ℕ, ∃ (n : ℕ) (G : Digraph (Fin n)),
    Nonempty (UpwardDrawing G) ∧ IsEmpty (UpwardBook G p) := upwardPlanar_pages_unbounded

/-- An upward planar digraph has no pair of opposite arcs. -/
example {V : Type} (G : Digraph V) (h : UpwardPlanar G) (u v : V) (a : G.Adj u v) :
    ¬ G.Adj v u := by
  obtain ⟨D⟩ := h
  intro b
  have h1 := D.rising u v a (show (0 : unitInterval) < 1 from zero_lt_one)
  have h2 := D.rising v u b (show (0 : unitInterval) < 1 from zero_lt_one)
  simp only [Path.source, Path.target] at h1 h2
  exact lt_asymm h1 h2

/-- Two vertices joined by an arc, drawn as a vertical segment. -/
example : UpwardPlanar (line 2).graph := (line_good 2).upwardPlanar

/-- The path `0 → 1 → 2 → 3` with the arcs `0 → 2` and `1 → 3`. -/
def crossed : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (0, 2), (1, 3)]

/-- Its arcs `0 → 2` and `1 → 3` alternate in every order, so one page is not enough. -/
example : IsEmpty (UpwardBook crossed 1) := by
  refine ⟨fun B => ?_⟩
  have h01 := B.forward 0 1 (by simp [crossed])
  have h12 := B.forward 1 2 (by simp [crossed])
  have h23 := B.forward 2 3 (by simp [crossed])
  exact B.noncrossing 0 2 (by simp [crossed]) 1 3 (by simp [crossed]) h01 h12 h23
    (Subsingleton.elim _ _)

/-- Two pages are enough for it. -/
example : Nonempty (UpwardBook crossed 2) := by
  have key : ∀ u v w z : Fin 4,
      (u, v) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (0, 2), (1, 3)] →
      (w, z) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (0, 2), (1, 3)] →
      u.val < w.val → w.val < v.val → v.val < z.val →
        (if u = 1 then (1 : Fin 2) else 0) ≠ if w = 1 then 1 else 0 := by
    intro u v w z h h'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨{
    position := Fin.val
    position_injective := Fin.val_injective
    forward := fun u v h => by revert u v; simp only [crossed]; decide
    page := fun u _ _ => if u = 1 then 1 else 0
    noncrossing := fun u v h w z h' => key u v w z h h' }⟩

/-- For `p = 1` there are four gadgets. The sweep of `D 1` starts with a path of 20 vertices
and ends with the arc from its first to its last vertex. -/
example : path 1 1 0 = List.range 20 ∧ path 1 1 (moves 1 1).length = [0, 19] := by
  decide +kernel

/-- info: 'UpwardBooks.upwardPlanar_pages_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms upwardPlanar_pages_unbounded

/-- info: 'UpwardBooks.no_constant_number_of_pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_constant_number_of_pages

/-- info: 'UpwardBooks.sweepDigraph_upwardPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sweepDigraph_upwardPlanar

/-- info: 'UpwardBooks.D_upwardPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D_upwardPlanar

/-- info: 'UpwardBooks.D_pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D_pages

/-- info: 'UpwardBooks.D_no_book' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D_no_book

/-- info: 'UpwardBooks.paths_of_length_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms paths_of_length_two

end UpwardBooks
