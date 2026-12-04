import HomBlockWords

namespace HomHardness.Blocks
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

def Block.popOne (a : T) : Block T := .branch a .skip .skip .skip

def Block.dropBy (src dest : T) : Block T :=
  .loop src (.popOne dest) (.popOne dest)

theorem popOne_exec (a : T) (s : Store T) :
    Executes o (.popOne a) s 2 (update s a (s a).tail) := by
  cases hs : s a with
  | nil =>
    have hu : update s a [] = s := by rw [← hs]; exact update_eq_self _ _
    simpa [Block.popOne,hu] using (Executes.empty (o := o)
      (a := Block.skip) (b := Block.skip) (c := Block.skip) hs (Executes.skip s))
  | cons b w =>
    cases b
    · exact Executes.zero hs (Executes.skip _)
    · exact Executes.one hs (Executes.skip _)

/-- Drop as many bits as the source counter contains, consuming that counter. -/
theorem dropBy_exec (a b : T) (hab : a≠b) (w : Word) (s : Store T) (hs : s a=w) :
    Executes o (.dropBy a b) s (3*w.length+1)
      (update (update s a []) b ((s b).drop w.length)) := by
  induction w generalizing s with
  | nil =>
    have hu : update (update s a []) b (s b) = s := by
      funext j
      by_cases ha : j=a <;> by_cases hb : j=b <;> (try subst j) <;> simp_all
    simpa [Block.dropBy,hu] using (Executes.done (o := o)
      (a := Block.popOne b) (b := Block.popOne b) hs)
  | cons bit w ih =>
    let s₀ := update s a w
    let s₁ := update s₀ b (s b).tail
    have hb : s₀ b=s b := by simp [s₀,Ne.symm hab]
    have ha : s₁ a=w := by simp [s₁,s₀,hab]
    have hstep : Executes o (.popOne b) s₀ 2 s₁ := by
      simpa only [s₁,hb] using (popOne_exec (o := o) b s₀)
    have ht : (s b).tail.drop w.length = (s b).drop (bit :: w).length := by
      cases hb' : s b <;> simp
    have hf : update (update s₁ a []) b ((s₁ b).drop w.length) =
        update (update s a []) b ((s b).drop (bit :: w).length) := by
      funext j
      by_cases hja : j=a <;> by_cases hjb : j=b <;> (try subst j) <;>
        simp_all [s₁,s₀,Ne.symm hab]
    have hh : 3*(bit :: w).length+1=1+(2+(3*w.length+1)) := by simp; omega
    rw [hh,← hf]
    cases bit
    · exact Executes.loopZero hs hstep (ih s₁ ha)
    · exact Executes.loopOne hs hstep (ih s₁ ha)

end HomHardness.Blocks

#print axioms HomHardness.Blocks.popOne_exec
#print axioms HomHardness.Blocks.dropBy_exec
