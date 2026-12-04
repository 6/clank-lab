import HomWordBlocks

namespace HomHardness.Blocks
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block

/-- Prepend a fixed word using only one push per bit (and one initial no-op). -/
def literal (t : T) : Word → Block T
  | [] => .skip
  | b :: w => .seq (literal t w) (.push t b)

def move (a b : T) : Block T := .loop a (.push b false) (.push b true)
def fork (a b c : T) : Block T :=
  .loop a (.seq (.push b false) (.push c false)) (.seq (.push b true) (.push c true))
def copy (a b tmp : T) : Block T := .seq (move a tmp) (fork tmp a b)
def erase (a : T) : Block T := .loop a .skip .skip

/-- Read a unary header, accumulate its value on a counter, and leave the suffix in place. -/
def tokenLoop (src counter flag : T) : Block T :=
  .loop flag .skip (.branch src .skip .skip (.seq (.push counter true) (.push flag true)))

def token (src counter flag : T) : Block T := .seq (.push flag true) (tokenLoop src counter flag)

end Block

theorem literal_exec (s : Store T) (t : T) (w : Word) :
    Executes o (.literal t w) s (w.length+1) (update s t (w ++ s t)) := by
  induction w with
  | nil => simpa [Block.literal] using (Executes.skip (o := o) s)
  | cons b w ih =>
    have h := Executes.seq ih (Executes.push t b _)
    simpa [Block.literal, Nat.add_assoc] using h

theorem move_exec (a b : T) (hab : a ≠ b) (w : Word) (s : Store T) (hs : s a = w) :
    Executes o (.move a b) s (2*w.length+1)
      (update (update s a []) b (w.reverse ++ s b)) := by
  induction w generalizing s with
  | nil =>
    have hu : update (update s a []) b (s b) = s := by
      funext j
      by_cases ha : j = a <;> by_cases hb : j = b <;> (try subst j) <;> simp_all
    simpa [Block.move,hu] using (Executes.done (o := o)
      (a := Block.push b false) (b := Block.push b true) hs)
  | cons bit w ih =>
    let s' := update (update s a w) b (bit :: s b)
    have ha : s' a = w := by simp [s',hab]
    have hb : (update s a w) b = s b := by simp [Ne.symm hab]
    have hf : update (update s' a []) b (w.reverse ++ s' b) =
        update (update s a []) b ((bit :: w).reverse ++ s b) := by
      funext j
      by_cases hja : j=a <;> by_cases hjb : j=b <;> (try subst j) <;>
        simp_all [s',List.append_assoc]
    have hh : 2*(bit :: w).length+1 = 1+(1+(2*w.length+1)) := by simp; omega
    rw [hh, ← hf]
    have hpush : Executes o (.push b bit) (update s a w) 1 s' := by
      simpa only [hb,s'] using (Executes.push (o := o) b bit (update s a w))
    cases bit with
    | false => exact Executes.loopZero hs hpush (ih s' ha)
    | true => exact Executes.loopOne hs hpush (ih s' ha)

theorem fork_exec (a b c : T) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (w : Word) (s : Store T) (hs : s a = w) :
    Executes o (.fork a b c) s (3*w.length+1)
      (update (update (update s a []) b (w.reverse ++ s b)) c (w.reverse ++ s c)) := by
  induction w generalizing s with
  | nil =>
    have hu : update (update (update s a []) b (s b)) c (s c) = s := by
      funext j
      by_cases ha : j=a <;> by_cases hb : j=b <;> by_cases hc : j=c <;> (try subst j) <;> simp_all
    simpa [Block.fork,hu] using (Executes.done (o := o)
      (a := Block.seq (.push b false) (.push c false))
      (b := Block.seq (.push b true) (.push c true)) hs)
  | cons bit w ih =>
    let s' := update (update (update s a w) b (bit :: s b)) c (bit :: s c)
    have ha : s' a = w := by simp [s',hab,hac]
    have hb : (update s a w) b = s b := by simp [Ne.symm hab]
    have hc : (update (update s a w) b (bit :: s b)) c = s c := by
      simp [Ne.symm hac,Ne.symm hbc]
    have hf : update (update (update s' a []) b (w.reverse ++ s' b)) c (w.reverse ++ s' c) =
        update (update (update s a []) b ((bit :: w).reverse ++ s b)) c
          ((bit :: w).reverse ++ s c) := by
      funext j
      by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjc : j=c <;> (try subst j) <;>
        simp_all [s',List.append_assoc,Ne.symm hbc]
    have hh : 3*(bit :: w).length+1 = 1+(2+(3*w.length+1)) := by simp; omega
    rw [hh, ← hf]
    have hpush : Executes o (.seq (.push b bit) (.push c bit)) (update s a w) 2 s' := by
      have h₁ := Executes.push (o := o) b bit (update s a w)
      rw [hb] at h₁
      have h₂ := Executes.push (o := o) c bit (update (update s a w) b (bit :: s b))
      rw [hc] at h₂
      exact Executes.seq h₁ h₂
    cases bit with
    | false => exact Executes.loopZero hs hpush (ih s' ha)
    | true => exact Executes.loopOne hs hpush (ih s' ha)

theorem copy_exec (a b tmp : T) (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store T) (ht : s tmp=[]) :
    Executes o (.copy a b tmp) s (5*(s a).length+2) (update s b (s a ++ s b)) := by
  let s' := update (update s a []) tmp ((s a).reverse ++ s tmp)
  have h₁ := move_exec (o := o) a tmp hat (s a) s rfl
  have h₂ := fork_exec (o := o) tmp a b (Ne.symm hat) (Ne.symm hbt) hab
    (s a).reverse s' (by simp [s',ht])
  have hf : update (update (update s' tmp []) a ((s a).reverse.reverse ++ s' a)) b
      ((s a).reverse.reverse ++ s' b) = update s b (s a ++ s b) := by
    funext j
    by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjt : j=tmp <;> (try subst j) <;>
      simp_all [s',Ne.symm hab,Ne.symm hbt,Ne.symm hat]
  rw [← hf]
  have he := Executes.seq h₁ h₂
  convert he using 1
  simp [Block.copy]
  omega

theorem erase_exec (a : T) (w : Word) (s : Store T) (hs : s a=w) :
    Executes o (.erase a) s (2*w.length+1) (update s a []) := by
  induction w generalizing s with
  | nil =>
    have hu : update s a [] = s := by rw [← hs]; exact update_eq_self _ _
    simpa [hu,Block.erase] using (Executes.done (o := o) (a := Block.skip) (b := Block.skip) hs)
  | cons b w ih =>
    have hh : 2*(b::w).length+1=1+(1+(2*w.length+1)) := by simp; omega
    rw [hh]
    have hx := ih (update s a w) (by simp)
    rw [update_idem] at hx
    cases b
    · exact Executes.loopZero hs (Executes.skip _) hx
    · exact Executes.loopOne hs (Executes.skip _) hx

end HomHardness.Blocks

#print axioms HomHardness.Blocks.literal_exec
#print axioms HomHardness.Blocks.move_exec
#print axioms HomHardness.Blocks.fork_exec
#print axioms HomHardness.Blocks.copy_exec
#print axioms HomHardness.Blocks.erase_exec
