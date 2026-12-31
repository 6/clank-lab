import RoundFair
import RoundLadder
open Lean.Grind Std TriangleRectangle TriangleLadder
namespace TriangleRound.Law
set_option linter.unusedSectionVars false
variable {Ω X R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {L : Law Ω X R} {A B C D : X} {i j k : Color}

/-- Colours numbered 0,1,2.
This is a function of the vector alone, including for tied coordinates. -/
noncomputable def choose (p : Color → R) : Color := by
  classical
  exact if 1 ≤ 2 * p 0 then 0 else
    if 1 ≤ 2 * p 1 then 1 else
    if 1 ≤ 2 * p 2 then 2 else
    if 4 * p 0 < 1 ∧ p 0 ≤ p 1 ∧ p 0 ≤ p 2 then 0 else
    if 4 * p 1 < 1 ∧ p 1 ≤ p 2 then 1 else
    if 4 * p 2 < 1 then 2 else 1

noncomputable def rounded (L : Law Ω X R) (A : X) := choose (L.p A)

/-- Including priority among heavy entries. -/
theorem firstHeavy (a : ¬ L.Small A) (h : L.rounded A = i) :
    1 ≤ 2 * L.p A i ∧ ∀ j, 1 ≤ 2 * L.p A j → i.val ≤ j.val := by
  have h3 : 1 ≤ 2 * L.p A 0 ∨ 1 ≤ 2 * L.p A 1 ∨ 1 ≤ 2 * L.p A 2 := by
    apply Classical.byContradiction
    intro g
    apply a
    intro j
    rcases std.cases j with e|e|e <;> subst j <;> grind
  unfold rounded choose at h
  split at h
  · subst i
    exact ⟨by assumption, fun _ _ => Nat.zero_le _⟩
  split at h
  · subst i
    refine ⟨by assumption, ?_⟩
    intro j hj
    rcases std.cases j with e|e|e <;> subst j <;> first | decide | grind
  split at h
  · subst i
    refine ⟨by assumption, ?_⟩
    intro j hj
    rcases std.cases j with e|e|e <;> subst j <;> first | decide | grind
  grind

/-- Priority for the first
minimum in the second branch, including ties. -/
theorem firstMinimum (a : L.Small A) (low : ∃ x, 4 * L.p A x < 1) :
    ∀ j, L.p A (L.rounded A) ≤ L.p A j ∧
      (L.p A (L.rounded A) = L.p A j → (L.rounded A).val ≤ j.val) := by
  obtain ⟨x,hx⟩ := low
  have lt : 4 * L.p A 0 < 1 ∨ 4 * L.p A 1 < 1 ∨ 4 * L.p A 2 < 1 := by
    rcases std.cases x with e|e|e <;> subst x <;> grind
  have := a 0
  have := a 1
  have := a 2
  intro j
  unfold rounded choose
  rcases std.cases j with e|e|e <;> subst j <;> grind


theorem lowChosen (t : Three i j k)
    (hi : 5 * L.p A i = 2) (hj : 5 * L.p A j = 2) (hk : 5 * L.p A k = 1) :
    L.rounded A = k := by
  have a : L.Small A := by
    intro x
    rcases t.cases x with e|e|e <;> subst x <;> grind
  have h := (firstMinimum a ⟨k,by grind⟩ k).1
  rcases t.cases (L.rounded A) with e|e|e <;> rw [e] at h <;> grind


theorem middle (a : L.Small A) (low : ∀ x, 1 ≤ 4 * L.p A x) : L.rounded A = 1 := by
  have := a 0
  have := a 1
  have := a 2
  have := low 0
  have := low 1
  have := low 2
  unfold rounded choose
  grind


theorem Rect.heavy (r : L.Rect A B C D)
    (ai : 1 ≤ 2 * L.p A i) (bi : 1 ≤ 2 * L.p B i) (ci : 1 ≤ 2 * L.p C i) : False := by
  have := r.bound (i := i) (by grind)
  have := r.swap.bound (i := i) (by grind)
  have := L.nonneg D i
  exact r.abc.2 i (by grind) (by grind) (by grind)


theorem Rect.twoRounded (r : L.Rect A B C D) (a : L.Full A) (b : L.Full B)
    (c : ¬ L.Full C) (d : ¬ L.Full D) : L.rounded A ≠ L.rounded C := by
  obtain ⟨i,j,k,t,ci,dj⟩ := r.misses a b c d
  obtain ⟨⟨hi,hj,hk⟩,_,ck,_,_⟩ := r.twoFull a b t ci dj
  rw [lowChosen t hi hj hk]
  intro e
  have := (firstHeavy (fun s => c s.full) e.symm).1
  grind

/-- No assumption on the fourth corner is needed here. -/
theorem Rect.oneRounded (r : L.Rect A B C D) (a : L.Small A)
    (b : ¬ L.Full B) (c : ¬ L.Full C)
    (ai : L.rounded A = i) (bi : L.rounded B = i) (ci : L.rounded C = i) : False := by
  obtain ⟨hb,pb⟩ := firstHeavy (fun s => b s.full) bi
  obtain ⟨hc,pc⟩ := firstHeavy (fun s => c s.full) ci
  have := r.sum a.full i
  have := L.nonneg D i
  have bi' : 2 * L.p B i = 1 := by grind
  have ci' : 2 * L.p C i = 1 := by grind
  obtain ⟨j,ij,bj⟩ := otherHalf b bi'
  obtain ⟨k,ik,ck⟩ := otherHalf c ci'
  have jk : j ≠ k := by
    intro h
    subst k
    exact r.samePalette a ij bi' ci' bj ck
  have t : Three i j k := ⟨ij,ik,jk⟩
  have hm := middle a (r.allQuarters a.full t bi' ci' bj ck)
  have pj := pb j (by grind)
  have pk := pc k (by grind)
  rcases t.cases 0 with e|e|e <;> grind

/-- At most two corners are full, with no assumption on their order. -/
def Thin (L : Law Ω X R) (A B C D : X) : Prop :=
  (L.Full A → L.Full B → ¬ L.Full C) ∧ (L.Full A → L.Full B → ¬ L.Full D) ∧
  (L.Full A → L.Full C → ¬ L.Full D) ∧ (L.Full B → L.Full C → ¬ L.Full D)

theorem Rect.smallCase (r : L.Rect A B C D) (h : L.Thin A B C D) (a : L.Small A)
    (ai : L.rounded A = i) (bi : L.rounded B = i) (ci : L.rounded C = i) : False := by
  have af := a.full
  unfold Thin at h
  by_cases b : L.Full B
  · exact (r.twoRounded af b (by grind) (by grind)) (ai.trans ci.symm)
  by_cases c : L.Full C
  · exact (r.mid.twoRounded af c b (by grind)) (ai.trans bi.symm)
  exact r.oneRounded a b c ai bi ci

/-- Applied to any one triple. -/
theorem Rect.roundTriple (r : L.Rect A B C D) (h : L.Thin A B C D) :
    L.rounded A = L.rounded B → L.rounded A ≠ L.rounded C := by
  intro ab ac
  by_cases a : L.Small A
  · exact r.smallCase h a rfl ab.symm ac.symm
  by_cases b : L.Small B
  · exact r.swap.smallCase (by unfold Thin at *; grind) b ab.symm rfl ac.symm
  by_cases c : L.Small C
  · exact r.mid.swap.smallCase (by unfold Thin at *; grind) c ac.symm rfl ab.symm
  exact r.heavy (firstHeavy a rfl).1 (firstHeavy b ab.symm).1 (firstHeavy c ac.symm).1

/-- No three equal corner labels. -/
def Clean (f : X → Color) (A B C D : X) : Prop :=
  (f A = f B → f A ≠ f C) ∧ (f A = f B → f A ≠ f D) ∧
  (f A = f C → f A ≠ f D) ∧ (f B = f C → f B ≠ f D)

/-- The local conclusion only
needs that no three corners are full. -/
theorem Rect.round (r : L.Rect A B C D) (h : L.Thin A B C D) :
    Clean L.rounded A B C D :=
  ⟨r.roundTriple h, r.last.roundTriple (by unfold Thin at *; grind),
    r.mid.last.roundTriple (by unfold Thin at *; grind),
    r.swap.mid.last.roundTriple (by unfold Thin at *; grind)⟩

#print axioms firstHeavy
#print axioms firstMinimum
#print axioms middle
#print axioms Rect.round
end TriangleRound.Law
