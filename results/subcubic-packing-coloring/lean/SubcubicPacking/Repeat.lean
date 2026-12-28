-- Coinciding outer neighbors.
import SubcubicPacking.Cycle

namespace Square.Graph
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

theorem repeatedBoth (g : G.Good c) (s : G.Thin x) (t : G.Thin y) :
    G.Win x x y y := by
  have i := small g s
  have j := small g t
  have m := g.atom x
  have n := g.atom y
  by_cases a : c x ≠ 0
  · apply rotate
    apply pair g a a; unfold L; bits
  by_cases b : c y ≠ 0
  · apply pair g b b; unfold L; bits
  apply quad g
  intro k f
  rcases f with rfl|rfl|rfl|rfl <;> unfold L <;> bits

theorem repeatedOne (g : G.Good c) (s : G.Thin x) (t : G.Spot y)
    (a : c y = 0) (b : c w ≠ 0)
    (r : At1 (c x ||| G.N c x)) : G.Win x x y w := by
  have i := g.atom w
  have j := g.atom x
  have k := cap t g
  apply triple g b
  unfold L; bits

theorem repeatedDone (g : G.Good c) (s : G.Thin x) (t : G.Spot y) (u : G.Spot w)
    (h : c y ≠ 0 ∨ c w ≠ 0) (r : At1 (c x ||| G.N c x)) : G.Win x x y w := by
  by_cases a : c y = 0
  · exact repeatedOne g s t a (h.resolve_left (fun f => f a)) r
  by_cases b : c w = 0
  · exact rotate (swap (rotate (repeatedOne g s u b a r)))
  have i := g.atom y
  have j := g.atom w
  apply pair g a b; unfold L; bits

theorem repeated (g : G.Good c) (s : G.Thin x) (t : G.Spot y) (u : G.Spot w)
    (i : x ≠ y) (j : x ≠ w) (h : c y ≠ 0 ∨ c w ≠ 0) : G.Win x x y w := by
  by_cases z : G.CanZero c x
  · have g' := white g z
    have m := small g' s
    apply repeatedDone g' s t u
    · rw [away i.symm,away j.symm]; exact h
    rw [here]; bits
  obtain ⟨v,e,a⟩ : ∃ v, G.E x v ∧ c v = 0 := by
    apply Classical.byContradiction
    intro n; exact z (fun v e a => n ⟨v,e,a⟩)
  have m : Sub (G.N c x) 0 := by
    apply cover; intro l f
    rw [s f e,a]; exact refl _
  have o := g.atom x
  apply repeatedDone g s t u h
  bits
