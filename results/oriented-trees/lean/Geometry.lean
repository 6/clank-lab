import TreeBalls

/-! Geometry from the two contractions and the split. This statement
counts original contacts for a family of crossings without assuming
the quotient is a tree, a root is already chosen, or the distances agree. -/
namespace Triad.Tree

variable {V U J H A I : Type} {E : V → V → Prop} {G : U → U → Prop}
  {D : J → J → Prop} {F : H → H → Prop} {h : H → H → H}
  {p : V → U} {s : J → U} {q : J → H}

def Closed (F : H → H → Prop) (B : H → Prop) :=
  ∀ n (f : (Fin n → H) → H), (∀ a, f (fun _ => a) = a) →
    (∀ x y, (∀ i, F (x i) (y i)) → F (f x) (f y)) →
    ∀ x, (∀ i, B (x i)) → B (f x)

theorem stepsClosed (F : H → H → Prop) (o : H) (n : Nat) : Closed F (Steps F o n) := by
  intro ar f idem poly x hx
  induction n generalizing x with
  | zero =>
    have eq (i) : x i = o := by have e := hx i; cases e; rfl
    rw [funext eq,idem]
    exact .nil
  | succ n ih =>
    have ex (i) : ∃ y, Steps F o n y ∧ F y (x i) := by
      cases hx i with
      | next p e => exact ⟨_,p,e⟩
    let y := fun i => Classical.choose (ex i)
    have h := fun i => Classical.choose_spec (ex i)
    exact .next (ih y (fun i => (h i).1)) (poly y x (fun i => (h i).2))

/-- Minimality needed from the lift at one position. A closed set
containing the trace against every second argument from one fixed
first argument must already contain every value. -/
def Saturated (F : H → H → Prop) (h : H → H → H) (x : I → H) :=
  ∀ B, Closed F B → ∀ i, (∀ j, B (h (x i) (x j))) → ∀ j, B (x j)

theorem Saturated.shrink {x : I → H} (S : Saturated F h x) : Shrink F h x := by
  rintro o n absorb ⟨i,p⟩ bound
  exact S _ (stepsClosed F o n) i (fun j => absorb _ _ p (bound j))

/-- One layer of the quotient, starting with a tree E on at most
three leaves. Contract to G, split to D, contract to F. Unit bands
can instead use identity maps throughout. -/
theorem geometry (tree : Rooted E) (three : Three E)
    (first : Contract E G p) (split : Expansion D G s) (last : Contract D F q)
    (W : TraceOp F h) (color : H → Bool) (flip : ∀ {a b}, F a b → color a ≠ color b)
    (unit : Bool) (i : I) (x y : I → A) (place : A → J)
    (inj : ∀ a b, place a = place b → a = b)
    (pass : ∀ j, Passage D q unit (place (x j)) (place (y j)))
    (adj : ∀ j, F (q (place (x j))) (q (place (y j))))
    (side : ∀ j k, color (q (place (x j))) = color (q (place (x k))))
    (left : Saturated F h (fun j => q (place (x j))))
    (right : Saturated F h (fun j => q (place (y j)))) :
    Bounds x y ∨ Bounds y x := by
  have aux := split.rooted (first.rooted tree)
  have leaf := split.three (first.three tree three)
  have quotient := last.rooted aux
  obtain ⟨o,center⟩ := W.center quotient (q (place (x i)))
  obtain ⟨r,rfl⟩ := last.onto o
  obtain ⟨T⟩ := quotient (q r)
  have sy (j k) : color (q (place (y j))) = color (q (place (y k))) := by
    have a := flip (adj j)
    rw [side j k] at a
    have b := flip (adj k)
    cases e : color (q (place (x k))) <;> cases f : color (q (place (y j))) <;>
      cases g : color (q (place (y k))) <;> simp [e,f,g] at a b ⊢
  have l := constant W T center color flip _ side (fun j => ⟨_,adj j⟩) left.shrink
  have w := constant W T center color flip _ sy (fun j => ⟨_,T.symm (adj j)⟩) right.shrink
  exact contacts aux leaf (last.fold aux) T i x y place inj pass (adj i)
    (fun j => l j i) (fun j => w j i)

#print axioms geometry
end Triad.Tree

namespace Triad.Tree
variable {H : Type} {F : H → H → Prop} {h : H → H → H}

/-- A two-sorted operation can act as a projection on the mixed tuples.
The edge law on monochromatic tuples then suffices. -/
theorem extendSides {n : Nat} (i : Fin n) (color : H → Bool)
    (flip : ∀ {x y}, F x y → color x ≠ color y)
    (f : (Fin n → H) → H)
    (poly : ∀ x y, (∀ j, color (x j) = color (x i)) →
      (∀ j, F (x j) (y j)) → F (f x) (f y)) :
    ∃ g : (Fin n → H) → H, (∀ x, (∀ j, color (x j) = color (x i)) → g x = f x) ∧
      (∀ x, (¬∀ j, color (x j) = color (x i)) → g x = x i) ∧
      ∀ x y, (∀ j, F (x j) (y j)) → F (g x) (g y) := by
  classical
  let mono := fun x : Fin n → H => ∀ j, color (x j) = color (x i)
  refine ⟨fun x => if mono x then f x else x i,fun _ e => ite_eq_left e,
    fun _ e => ite_eq_right e,?_⟩
  intro x y e
  have eq : mono x ↔ mono y := by
    have atJ (j) : color (x j) = color (x i) ↔ color (y j) = color (y i) := by
      have a := flip (e j)
      have b := flip (e i)
      revert a b
      cases color (x j) <;> cases color (x i) <;> cases color (y j) <;>
        cases color (y i) <;> decide
    exact ⟨fun u j => (atJ j).mp (u j),fun u j => (atJ j).mpr (u j)⟩
  change F (if mono x then f x else x i) (if mono y then f y else y i)
  by_cases test : mono x
  · rw [ite_eq_left test,ite_eq_left (eq.mp test)]
    exact poly _ _ test e
  · rw [ite_eq_right test,ite_eq_right (fun t => test (eq.mpr t))]
    exact e i

/-- Extend the binary trace on unlike sides by first projection.
The WNU equations themselves are only required within each side. -/
theorem traceOfWNU {n : Nat} (arity : 2 ≤ n)
    (color : H → Bool) (flip : ∀ {x y}, F x y → color x ≠ color y)
    (f : (Fin n → H) → H) (idem : ∀ x, f (fun _ => x) = x)
    (poly : ∀ x y, (∀ i, F (x i) (y i)) → F (f x) (f y))
    (wnu : ∀ (j : Fin n) x y, color x = color y →
      f (fun i => if i = j then y else x) = h x y) :
    TraceOp F (fun a b => if color a = color b then h a b else a) := by
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,by omega⟩
  have ne : j ≠ k := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  have same {a b c} (ab : F a b) (cb : F c b) : color a = color c := by
    have s := flip ab
    have t := flip cb
    revert s t
    cases color a <;> cases color b <;> cases color c <;> decide
  constructor
  · intro x
    simp only [ite_true]
    rw [← wnu j x x rfl]
    simpa using idem x
  · intro a b c d ab cd
    have eq : color a = color c ↔ color b = color d := by
      have s := flip ab
      have t := flip cd
      revert s t
      cases color a <;> cases color b <;> cases color c <;> cases color d <;> decide
    by_cases e : color a = color c
    · rw [ite_eq_left e,ite_eq_left (eq.mp e),← wnu j a c e,← wnu j b d (eq.mp e)]
      apply poly
      intro i
      split <;> assumption
    · rw [ite_eq_right e,ite_eq_right (fun f => e (eq.mpr f))]
      exact ab
  · intro a b c d ab cb ad
    have ac := same ab cb
    have bd : color b = color d := by
      have s := flip ab
      have t := flip ad
      revert s t
      cases color a <;> cases color b <;> cases color d <;> decide
    rw [ite_eq_left ac,ite_eq_left bd,← wnu j a c ac,← wnu k b d bd]
    apply poly
    intro i
    by_cases e : i = j
    · simpa only [e,ite_true,ite_eq_right ne] using cb
    · simp only [ite_eq_right e]
      split <;> assumption

#print axioms traceOfWNU
#print axioms extendSides
end Triad.Tree
