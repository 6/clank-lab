import RoundTwo
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound.Law
set_option linter.unusedSectionVars false
variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {L : Law Ω X R} {A B C D : X} {i j k : Color}

theorem Uniform.full (u : L.Uniform A) : L.Full A := by
  intro i
  have := u i
  grind

theorem Uniform.same (u : L.Uniform A) (e : L.p B = L.p A) : L.Uniform B := by
  unfold Uniform
  rw [e]
  exact u

def Apart (A B C D : X) := A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D

theorem Rect.apart (r : L.Rect A B C D) : Apart A B C D :=
  ⟨r.ac,r.ad,r.bc,r.bd⟩

variable (L)
theorem timesEleven (f : Ω → Nat) (cf : Count L.lab f) :
    L.E (fun w => 11 * f w) = 11 * L.E f := by
  have h : ∀ n : Nat, 11*n = n+n+n+n+n+n+n+n+n+n+n := by intro; omega
  simp (disch := round_count) only [h, L.add]
  grind

def row (A B : X) (w : Ω) : Row := (L.lab A w,L.lab B w)
variable {L}

theorem Uniform.agree (a : L.Uniform A) (b : L.Uniform B) (h : A ≠ B) :
    3 * L.E (fun w => hit (L.lab A w) (L.lab B w)) = 1 := by
  rw [L.agree h]
  have t : ∀ i, (3 * L.p A i) * (3 * L.p B i) = 1 * 1 := by
    intro i
    rw [a i,b i]
  have := t 0
  have := t 1
  have := t 2
  grind

theorem crossCount (a : L.Uniform A) (b : L.Uniform B) (c : L.Uniform C)
    (d : L.Uniform D) (h : Apart A B C D) :
    3 * L.E (fun w => cross (L.row A B w) (L.row C D w)) = 4 := by
  simp (disch := round_count) only [row, cross, L.add]
  have := a.agree c h.1
  have := a.agree d h.2.1
  have := b.agree c h.2.2.1
  have := b.agree d h.2.2.2
  grind

/-- On the common good outcomes. -/
theorem Rect.paired (r : L.Rect A B C D) (a : L.Uniform A) (b : L.Uniform B)
    (c : L.Uniform C) (d : L.Uniform D) :
    L.AE (fun w => ok (L.row A B w) (L.row C D w)) := by
  apply ((r.repeatAE a.full).and ((r.swap.repeatAE b.full).and
    ((r.flip.repeatAE c.full).and (r.flip.swap.repeatAE d.full)))).imp
  intro w h
  exact decide_eq_true h


theorem Rect.allUniform (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B) (c : L.Full C) :
    L.Uniform A ∧ L.Uniform B ∧ L.Uniform C ∧ L.Uniform D := by
  have u := r.threeFull a b c
  exact ⟨u,u.same (r.same a b),r.propagate a b u⟩

variable {F G Y Z : X}

/--
Use the middle edge of four disjoint rows. The finite ladder inequality
from Ladder.lean is used only where all full labels repeat. -/
theorem noAdjacent (r : L.Rect A B C D) (s : L.Rect C D F G) (t : L.Rect F G Y Z)
    (af : Apart A B F G) (ay : Apart A B Y Z) (cy : Apart C D Y Z)
    (c : L.Full C) (d : L.Full D) : False := by
  have uc := r.flip.edgeUniform s af c d
  have ud := uc.same (s.same c d)
  obtain ⟨ua,ub⟩ := r.flip.propagate c d uc
  obtain ⟨uf,ug⟩ := s.propagate c d uc
  obtain ⟨uy,uz⟩ := t.propagate uf.full ug.full uf
  have e := (r.paired ua ub uc ud).and ((s.paired uc ud uf ug).and (t.paired uf ug uy uz))
  have low := e.le 12 (fun _ => 1+1+1+1+1+1+1+1+1+1+1+1)
    (fun w => cross (L.row A B w) (L.row C D w) + cross (L.row A B w) (L.row F G w) +
      cross (L.row A B w) (L.row Y Z w) + cross (L.row C D w) (L.row F G w) +
      cross (L.row C D w) (L.row Y Z w) + cross (L.row F G w) (L.row Y Z w) +
      11 * hit (L.lab A w) (L.lab B w))
    (by round_count) (by unfold cross row; round_count)
    (fun _ => Nat.le_refl _) (fun _ h => grid _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2)
  simp (disch := (try simp only [row, cross]); round_count) only [L.add, L.unit, L.timesEleven] at low
  have := crossCount ua ub uc ud r.apart
  have := crossCount ua ub uf ug af
  have := crossCount ua ub uy uz ay
  have := crossCount uc ud uf ug s.apart
  have := crossCount uc ud uy uz cy
  have := crossCount uf ug uy uz t.apart
  have := ua.agree ub r.ab
  grind

#print axioms Rect.allUniform
#print axioms noAdjacent
end TriangleRound.Law
