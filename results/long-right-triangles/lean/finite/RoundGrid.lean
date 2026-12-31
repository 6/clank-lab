import RoundRule
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound.Law
set_option linter.unusedSectionVars false
variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {L : Law Ω X R} {A B C D : X} {i j k : Color}

/-- A grid in an
arbitrary site space, with each label triple forbidden pointwise, and no
triple having all three marginals 1/2 for a common colour. -/
structure OnGrid (L : Law Ω X R) (x : Int → Int → X) : Prop where
  inj : ∀ {i j k l}, x i j = x k l → i = k ∧ j = l
  labels : ∀ i j w, Clean (fun A => L.lab A w)
    (x i j) (x (i+1) j) (x i (j+1)) (x (i+1) (j+1))
  halves : ∀ i j colour,
    let h := fun A => 2 * L.p A colour = 1
    let a := x i j
    let b := x (i+1) j
    let d := x (i+1) (j+1)
    let c := x i (j+1)
    (h a → h b → ¬ h c) ∧ (h a → h b → ¬ h d) ∧
    (h a → h c → ¬ h d) ∧ (h b → h c → ¬ h d)

variable {x : Int → Int → X}

theorem OnGrid.rect (g : L.OnGrid x) (i j : Int) :
    L.Rect (x i j) (x (i+1) j) (x i (j+1)) (x (i+1) (j+1)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,⟨fun w => (g.labels i j w).1,fun c => (g.halves i j c).1⟩,
    ⟨fun w => (g.labels i j w).2.1,fun c => (g.halves i j c).2.1⟩,
    ⟨fun w => (g.labels i j w).2.2.1,fun c => (g.halves i j c).2.2.1⟩,
    ⟨fun w => (g.labels i j w).2.2.2,fun c => (g.halves i j c).2.2.2⟩⟩
  all_goals intro e; have := g.inj e; omega

theorem OnGrid.transpose (g : L.OnGrid x) : L.OnGrid (fun i j => x j i) := by
  refine ⟨fun h => ⟨(g.inj h).2,(g.inj h).1⟩,?_,?_⟩
  · intro i j w
    have r := (g.rect j i).mid
    exact ⟨r.abc.1 w,r.abd.1 w,r.acd.1 w,r.bcd.1 w⟩
  · intro i j c
    have r := (g.rect j i).mid
    exact ⟨r.abc.2 c,r.abd.2 c,r.acd.2 c,r.bcd.2 c⟩

theorem OnGrid.apart (g : L.OnGrid x) (i j k : Int) (jk : j ≠ k) :
    Apart (x i j) (x (i+1) j) (x i k) (x (i+1) k) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals exact fun h => jk (g.inj h).2


theorem OnGrid.horizontal (g : L.OnGrid x) (i j : Int) :
    L.Full (x i j) → ¬ L.Full (x (i+1) j) := by
  have r := g.rect i (j-1)
  rw [show j-1+1 = j by omega] at r
  exact noAdjacent r (g.rect i j) (g.rect i (j+1))
    (g.apart _ _ _ (by omega)) (g.apart _ _ _ (by omega)) (g.apart _ _ _ (by omega))

/-- With axes exchanged. -/
theorem OnGrid.vertical (g : L.OnGrid x) (i j : Int) :
    L.Full (x i j) → ¬ L.Full (x i (j+1)) :=
  g.transpose.horizontal j i

/-- The same function of the
marginal vector works simultaneously on all grids in the site space. -/
theorem OnGrid.round (g : L.OnGrid x) (i j : Int) :
    Clean L.rounded (x i j) (x (i+1) j) (x i (j+1)) (x (i+1) (j+1)) := by
  apply (g.rect i j).round
  have := g.horizontal i j
  have := g.horizontal i (j+1)
  unfold Thin
  grind

#print axioms OnGrid.horizontal
#print axioms OnGrid.vertical
#print axioms OnGrid.round
end TriangleRound.Law
