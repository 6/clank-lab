import Order6

/-!
  Challenge file for "A polyomino of order 6: an answer to a question of
  Barequet, Golomb and Klarner".

  Restates the headline definitions and theorems directly for `P38` (and the
  existential form), checks small sanity examples, and enforces standard-only
  axioms via `#guard_msgs`. Checked by the default `lake build`.
-/

namespace Challenge

open Order6

/-- Column heights `h = (5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2)` agree with `P38`. -/
theorem p38_staircase_spec (x y : Int) :
    (x, y) ∈ P38 ↔ 0 ≤ x ∧ x < 12 ∧ 0 ≤ y ∧ y < colHeight x :=
  p38_mem_iff x y

/-- Theorem 1(i): 38 distinct cells, edge-connected, hole-free, exact `12 × 5`
    bounding box, and non-rectangular. -/
theorem theorem_1_i :
    P38.Nodup ∧ P38.length = 38 ∧ Connected P38 ∧ HoleFree P38 ∧
    BoundingBox P38 12 5 ∧ (∀ (a b : Nat) (g : GridIso), ¬ Tiling P38 a b [g]) :=
  p38_part_i

/-- Theorem 1(ii): six pairwise disjoint rotation copies partition `R(12, 19)`. -/
theorem theorem_1_ii :
    ∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P38 12 19 gs :=
  p38_tiles_12x19_rotations

/-- Theorem 1(iii): no `k ∈ {1, 2, 3, 4, 5}` congruent copies under `D₄` partition any rectangle. -/
theorem theorem_1_iii (a b : Nat) (gs : List GridIso)
    (hk1 : 1 ≤ gs.length) (hk5 : gs.length ≤ 5) (ht : Tiling P38 a b gs) : False :=
  p38_no_tiling_lt_6 a b gs hk1 hk5 ht

/-- Combined Theorem 1 directly for `P38`. -/
theorem theorem_1_p38 :
    P38.Nodup ∧ P38.length = 38 ∧ Connected P38 ∧ HoleFree P38 ∧
    BoundingBox P38 12 5 ∧
    (∀ (a b : Nat) (g : GridIso), ¬ Tiling P38 a b [g]) ∧
    (∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P38 12 19 gs) ∧
    (∀ (a b : Nat) (gs : List GridIso), 1 ≤ gs.length → gs.length ≤ 5 → ¬ Tiling P38 a b gs) :=
  p38_order_six

/-- Existential statement of Theorem 1, witnessed by `P38`. -/
theorem theorem_1_exists :
    ∃ P : List Cell,
      P.Nodup ∧ P.length = 38 ∧ Connected P ∧ HoleFree P ∧ BoundingBox P 12 5 ∧
      (∃ gs : List GridIso, gs.length = 6 ∧ (∀ g ∈ gs, g.sym.isRotation) ∧ Tiling P 12 19 gs) ∧
      (∀ (a b : Nat) (gs : List GridIso), 1 ≤ gs.length → gs.length ≤ 5 → ¬ Tiling P a b gs) :=
  exists_order6_polyomino

-- Small sanity checks on definitions: the single cell tiles R(1, 1); L-tromino is connected.
example : Tiling [(0, 0)] 1 1 [⟨.r0, 0, 0⟩] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj hne; simp at hi hj; omega
  · intro c hc
    refine ⟨⟨.r0, 0, 0⟩, by simp, (0, 0), by simp, ?_⟩
    rcases c with ⟨x, y⟩
    simp [InRect] at hc
    exact Prod.ext (by simp [GridIso.apply, Sym.apply]; omega)
      (by simp [GridIso.apply, Sym.apply]; omega)

example : Connected [(0, 0), (1, 0), (0, 1)] := by
  intro u hu v hv
  have r0 : ∀ c ∈ ([(0, 0), (1, 0), (0, 1)] : List Cell),
      Reachable [(0, 0), (1, 0), (0, 1)] c (0, 0) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Reachable.refl (by decide)
    · exact Reachable.step (v := (0, 0)) (by decide) (by decide) (Or.inr ⟨rfl, Or.inl (by decide)⟩)
        (Reachable.refl (by decide))
    · exact Reachable.step (v := (0, 0)) (by decide) (by decide) (Or.inl ⟨rfl, Or.inl (by decide)⟩)
        (Reachable.refl (by decide))
  exact (r0 u hu).trans (r0 v hv).symm

/-- info: 'Challenge.theorem_1_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_i

/-- info: 'Challenge.theorem_1_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_ii

/-- info: 'Challenge.theorem_1_iii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_iii

/-- info: 'Challenge.theorem_1_p38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_p38

/-- info: 'Challenge.theorem_1_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_exists

end Challenge
