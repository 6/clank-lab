import HomWordBlocks

/-! An oracle-free tape can grow by at most one bit per literal instruction. -/
namespace HomHardness.Blocks
open Function
variable {T : Type} [DecidableEq T]

private theorem popped {s : Store T} {i : T} {v : Bool} {w : Word} (h : s i=v::w) (t : T) :
    ((update s i w) t).length≤(s t).length := by
  by_cases he : t=i
  · subst t; simp [h]
  · simp [he]

theorem tape_length {P : Block T} {s u : Store T} {f : ℕ}
    (he : Executes (fun _ => none) P s f u) (t : T) : (u t).length≤(s t).length+f := by
  induction he with
  | skip => omega
  | push i b s =>
    by_cases h : t=i
    · subst t; simp
    · simp [h]
  | query i s k h => cases h
  | seq _ _ h₁ h₂ => omega
  | empty _ _ ih => omega
  | zero h _ ih => have hh := popped h t; omega
  | one h _ ih => have hh := popped h t; omega
  | done => omega
  | loopZero h _ _ ih ih' => have hh := popped h t; omega
  | loopOne h _ _ ih ih' => have hh := popped h t; omega

end HomHardness.Blocks
#print axioms HomHardness.Blocks.tape_length
