import Main
namespace LV
open Classical

variable {n : Nat} (A : Board n)

/-- Parity for appending y to the increasing list of a hyperplane.
Only membership of the list matters when the entries are distinct. -/
def above (y : A.E) : List A.E → Bool
  | [] => false
  | a :: as => A.lt y a ^^ above y as

theorem above_erase (x y : A.E) (l : List A.E) (hx : x ∈ l) :
    above A y (l.erase x) = (A.lt y x ^^ above A y l) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases e : a = x
    · subst a
      simp [above]
    · have h : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simp [e]), above, ih h, above]
      rw [← Bool.xor_assoc, Bool.xor_comm (A.lt y a), Bool.xor_assoc]

/-- Necessary incidence at a simplex on facet labels s. For each x in s,
the opposite vertex is a cocircuit with zero set s minus x. Up to a row
sign it is χ(s minus x, y) on the remaining labels. All such cocircuits
must agree with the same tope there. We even drop the condition at x. -/
def OppositeVertices (s : A.S) : Prop :=
  ∃ (l : List A.E) (t : A.E → Bool), (∀ x, A.has s x → x ∈ l) ∧
    ∀ x, A.has s x → ∃ d : Bool, ∀ y, ¬ A.has s y →
      (d ^^ above A y (l.erase x) ^^ A.f (A.ins (A.del s x) y)) = t y

theorem vertexFactors (s : A.S) (h : OppositeVertices A s) : Factor A s := by
  obtain ⟨l, t, mem, opp⟩ := h
  have rows (x : A.E) : ∃ d : Bool, A.has s x → ∀ y, ¬ A.has s y →
      (d ^^ above A y (l.erase x) ^^ A.f (A.ins (A.del s x) y)) = t y := by
    by_cases hx : A.has s x
    · obtain ⟨d, hd⟩ := opp x hx
      exact ⟨d, fun _ => hd⟩
    · exact ⟨false, fun h => (hx h).elim⟩
  refine ⟨fun x => (rows x).choose, fun y => above A y l ^^ t y, ?_⟩
  intro x y hx hy
  have eq := (rows x).choose_spec hx y hy
  rw [above_erase A x y l (mem x hx)] at eq
  have cancel (d a b c u : Bool) (e : (d ^^ (a ^^ b) ^^ c) = u) :
      (a ^^ c) = (d ^^ (b ^^ u)) := by
    subst u
    cases d <;> cases a <;> cases b <;> cases c <;> rfl
  exact cancel _ _ _ _ _ eq

theorem noSimplex :
    rowGP example96 53 ∧
    ∀ s, example96.size s = 53 → ¬ OppositeVertices example96 s := by
  have C := construction seed (goodSeed checked) (seedGap checked)
  exact ⟨noMutation.1, fun s hs h => C.2 s hs (vertexFactors _ s h)⟩

#print axioms noSimplex
end LV
