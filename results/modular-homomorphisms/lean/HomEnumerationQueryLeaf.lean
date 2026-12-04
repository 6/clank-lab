import HomQuotientQuery
import HomNestedCertificate

namespace HomHardness.Blocks.CounterScan.QueryLeaf
open Function HomTransfer HomRelCode HomRelDigits HomDigits
open HomDigitLabels.RowMachine HomDigitLabels.CopyTable HomDigitLabels.QueryMachine
variable {A P : Type} [LinearOrder A] [DecidableEq P] {b : ℕ}
variable {sig : Signature.{0}} {o : Word → Option ℕ}

abbrev Tape (b : ℕ) (P : Type) := HomDigitLabels.CopyTable.T b ⊕ P

def frame (s : Store (HomDigitLabels.CopyTable.T b)) (f : Store P) : Store (Tape b P) :=
  Sum.elim s f

theorem frame_update (s : Store (HomDigitLabels.CopyTable.T b)) (f : Store P)
    (t : HomDigitLabels.CopyTable.T b) (w : Word) :
    update (frame s f) (.inl t) w=frame (update s t w) f := by
  funext q
  cases q <;> simp [frame]

omit [DecidableEq P] in
theorem extend_frame (s old : Store (HomDigitLabels.CopyTable.T b)) (f : Store P) :
    extend Sum.inl s (frame old f)=frame s f := by
  funext q
  cases q with
  | inl q => exact Sum.inl_injective.extend_apply _ _ q
  | inr q =>
    have hn : ¬∃ t : HomDigitLabels.CopyTable.T b, Sum.inl t=(Sum.inr q : Tape b P) := by simp
    rw [extend_apply' _ _ _ hn]
    rfl

/-- The physical quotient query leaves every protected outer tape untouched.
Live witness coordinate tapes belong to its private core and are retained by sigma. -/
theorem physical_query_framed (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (w tail : Word) (f : Store P) :
    Executes o ((HomDigitLabels.QueryMachine.program b symbols).reindex Sum.inl)
      (frame (σ (fun j => (g j).coordinate.val) w [] 0 (x.encode symbols++tail) 0) f)
      (HomDigitLabels.QueryMachine.work g x.rows symbols tail)
      (frame (σ (fun j => (g j).coordinate.val)
        (((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse++w) [] 0 tail 0) f) := by
  have h := (HomDigitLabels.QueryMachine.physical_query (o := o) x g symbols w tail).reindex
    Sum.inl Sum.inl_injective (frame (σ (fun j => (g j).coordinate.val) w [] 0 (x.encode symbols++tail) 0) f)
  simpa only [extend_frame] using h

/-- A preserved source copy is cloned into the working master at each leaf. -/
def prepared (saved : P) (symbols : List sig.Symbol) : Block (Tape b P) :=
  .seq (.copy (.inr saved) (.inl master) (.inl tmp))
    ((HomDigitLabels.QueryMachine.program b symbols).reindex Sum.inl)

theorem prepared_exec (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (w tail : Word) (saved : P) (f : Store P)
    (hf : f saved=x.encode symbols++tail) :
    Executes o (prepared saved symbols)
      (frame (σ (fun j => (g j).coordinate.val) w [] 0 [] 0) f)
      (5*(x.encode symbols++tail).length+2+HomDigitLabels.QueryMachine.work g x.rows symbols tail)
      (frame (σ (fun j => (g j).coordinate.val)
        (((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse++w) [] 0 tail 0) f) := by
  let s := σ (fun j => (g j).coordinate.val) w [] 0 [] 0
  have h := copy_exec (o := o) (Sum.inr saved : Tape b P) (.inl master) (.inl tmp)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (frame s f) rfl
  change Executes _ _ _ (5*(f saved).length+2)
    (update (frame s f) (.inl master) (f saved++[])) at h
  rw [hf,List.append_nil,frame_update] at h
  have hs : update s master (x.encode symbols++tail)=
      σ (fun j => (g j).coordinate.val) w [] 0 (x.encode symbols++tail) 0 := upd_master _ _ _ _ _ _ _
  rw [hs] at h
  exact Executes.seq h (physical_query_framed x g symbols w tail f)

theorem prepared_cost (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (tail : Word) :
    5*(x.encode symbols++tail).length+2+HomDigitLabels.QueryMachine.work g x.rows symbols tail
      ≤ (40*b+57+HomDigitLabels.QueryMachine.tablesConstant b symbols)*
        ((x.encode symbols).length+tail.length+1)^2 := by
  have ht := HomDigitLabels.QueryMachine.physical_query_cost x g symbols tail
  rw [List.length_append]
  have hl : (x.encode symbols).length+tail.length+1≤
      ((x.encode symbols).length+tail.length+1)^2 := by nlinarith
  nlinarith

/-- Enumeration uses the same live coordinate tapes as the query machine. -/
def liveCoordinate (j : Fin b) : Tape b P :=
  .inl (.inl (embed (.boundary j)))

omit [DecidableEq P] in
@[simp] theorem frame_coordinate (u : Fin b → ℕ) (w input : Word) (f : Store P) (j : Fin b) :
    frame (σ u w [] 0 input 0) f (liveCoordinate j)=List.replicate (u j) true := rfl

omit [DecidableEq P] in
@[simp] theorem frame_protected (s : Store (HomDigitLabels.CopyTable.T b))
    (f : Store P) (q : P) : frame s f (.inr q)=f q := rfl

/-- Direct slot for the independently built pin stage. The stage begins with
exactly the unread tail and the query collector and must prove its own answer
validity and cost. All outer pending counters are in the unchanged frame f. -/
theorem prepared_then (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (w tail : Word) (saved : P) (f : Store P)
    (hf : f saved=x.encode symbols++tail) (pinStage : Block (Tape b P))
    (m : ℕ) (t : Store (Tape b P))
    (hp : Executes o pinStage
      (frame (σ (fun j => (g j).coordinate.val)
        (((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse++w) [] 0 tail 0) f)
      m t) :
    Executes o (.seq (prepared saved symbols) pinStage)
      (frame (σ (fun j => (g j).coordinate.val) w [] 0 [] 0) f)
      (5*(x.encode symbols++tail).length+2+HomDigitLabels.QueryMachine.work g x.rows symbols tail+m) t :=
  Executes.seq (prepared_exec x g symbols w tail saved f hf) hp

end HomHardness.Blocks.CounterScan.QueryLeaf
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.prepared_exec
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.prepared_cost

#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.prepared_then
