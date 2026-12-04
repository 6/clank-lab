import HomSATJointTables

namespace HomHardness.SATJoint
open Function Blocks TemplateMachine

def headStore (i : Word) (n : ℕ) : Store Tape
  | .inl t => TemplateMachine.store i (ones n) [] [] [] [] t
  | .inr .remaining => ones n
  | .inr _ => []

def headBlock (m : ℕ) (xs : Template) : Block Tape :=
  .seq (.token src (.inl .count) flag)
    (.seq (.copy (.inl .count) (.inr .remaining) counter)
      ((TemplateMachine.loopBlock m xs).reindex Sum.inl))

def headCost (m : ℕ) (xs : Template) (n : ℕ) : ℕ :=
  4*n+5+(5*n+2+rowsCost m xs 0 n)

theorem head_exec (o : Word → Option ℕ) (m n : ℕ) (xs : Template) (tail : Word) :
    Executes o (headBlock m xs) (update (fun _ => []) src (unary n++tail))
      (headCost m xs n)
      (store tail (rowsWord m xs 0 n).reverse (n*m) (n*xs.length) n) := by
  let s₁ : Store Tape := update (update (fun _ => []) src tail) (.inl .count) (ones n)
  have h₁ := token_exec (o := o) src (.inl .count) flag
    (by decide) (by decide) (by decide) n tail
    (update (fun _ => []) src (unary n++tail)) (by simp) (by simp [src,flag])
  simp only [update_idem] at h₁
  have h₁' : Executes o (.token src (.inl .count) flag)
      (update (fun _ => []) src (unary n++tail)) (4*n+5) s₁ := by
    simpa [s₁,src,ones] using h₁
  have h₂ := copy_exec (o := o) (.inl .count) (.inr .remaining) counter
    (by decide) (by decide) (by decide) s₁ (by simp [s₁,src,counter])
  have hv : update s₁ (.inr .remaining) (s₁ (.inl .count)++s₁ (.inr .remaining))=headStore tail n := by
    funext j; rcases j with j|j <;> cases j <;>
      simp [s₁,headStore,src,TemplateMachine.store,Function.update]
  rw [hv] at h₂
  have h₃ := SATStages.templates_frame (o := o) (Sum.inl : TemplateMachine.Tape → Tape)
    Sum.inl_injective (headStore tail n) m xs n 0 0 tail [] []
    (by intro j; simp [headStore])
  have hv₃ : update (update (update (update (headStore tail n) (.inl .count) [])
      (.inl .base) (ones (0+n*m))) (.inl .rev) ((rowsWord m xs 0 n).reverse++[]))
      (.inl .clauses) (ones (0+n*xs.length))=
      store tail (rowsWord m xs 0 n).reverse (n*m) (n*xs.length) n := by
    funext j; rcases j with j|j <;> cases j <;>
      simp [headStore,store,TemplateMachine.store,Function.update]
  rw [hv₃] at h₃
  have he := Executes.seq h₁' (Executes.seq h₂ h₃)
  simpa [headBlock,headCost,s₁,ones,List.append_nil,src] using he

def pinLoc : PinMachine.Tape → Tape
  | 0 => src | 1 => counter | 2 => flag | 3 => temp
  | 4 => rev | 5 => .inr .pinbase | 6 => clauses | _ => .inr .remaining

theorem pinLoc_injective : Injective pinLoc := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [pinLoc,src,counter,flag,rev,temp,clauses]

def pinEnd (tail output : Word) (base h pinbase : ℕ) : Store Tape :=
  update (store tail output base h 0) (.inr .pinbase) (ones pinbase)

theorem pins_exec (o : Word → Option ℕ) (m base h : ℕ) (pins : List (Option ℕ)) (tail output : Word) :
    Executes o ((PinMachine.loopBlock m).reindex pinLoc)
      (store (PinMachine.pinsWord pins++tail) output base h pins.length)
      (PinMachine.pinsCost m 0 pins)
      (pinEnd tail ((PinMachine.pinsBody m 0 pins).reverse++output) base
        (h+(pins.map PinMachine.pinCount).sum) (pins.length*m)) := by
  have hp := SATStages.pins_frame (o := o) pinLoc pinLoc_injective
    (store (PinMachine.pinsWord pins++tail) output base h pins.length) m 0 h pins tail output
    (by intro j; fin_cases j <;> simp [pinLoc,src,counter,flag,temp,rev,clauses,store,
      TemplateMachine.store,PinMachine.store,ones])
  convert hp using 1
  funext j; rcases j with j|j <;> cases j <;>
    simp [pinLoc,pinEnd,store,TemplateMachine.store,Function.update,src,counter,flag,temp,rev,clauses]

variable {R : Type}
def program (m : ℕ) (xs : Template) (arity : R → ℕ) (bad : R → List (List ℕ)) (symbols : List R) : Block Tape :=
  .seq (headBlock m xs) (.seq (tables m arity bad symbols)
    (.seq ((PinMachine.loopBlock m).reindex pinLoc) (TemplateMachine.finishBlock.reindex Sum.inl)))

def programBody (m n : ℕ) (xs : Template) (bad rows : R → List (List ℕ))
    (symbols : List R) (pins : List (Option ℕ)) : Word :=
  rowsWord m xs 0 n++tablesBody m bad rows symbols++PinMachine.pinsBody m 0 pins

def programCount (n : ℕ) (xs : Template) (bad rows : R → List (List ℕ))
    (symbols : List R) (pins : List (Option ℕ)) : ℕ :=
  n*xs.length+tablesCount bad rows symbols+(pins.map PinMachine.pinCount).sum

def programCost (m n : ℕ) (xs : Template) (bad rows : R → List (List ℕ))
    (symbols : List R) (pins : List (Option ℕ)) : ℕ :=
  headCost m xs n+(tablesCost m bad rows (PinMachine.pinsWord pins) symbols+
    (PinMachine.pinsCost m 0 pins+finishCost (n*m) (programCount n xs bad rows symbols pins)
      (programBody m n xs bad rows symbols pins)))

noncomputable def machine (m : ℕ) (xs : Template) (arity : R → ℕ)
    (bad : R → List (List ℕ)) (symbols : List R) : Machine :=
  (program m xs arity bad symbols).machine src (.inl .out)

theorem machine_execute (o : Word → Option ℕ) (m n : ℕ) (xs : Template)
    (arity : R → ℕ) (bad rows : R → List (List ℕ)) (symbols : List R)
    (hb : ∀r∈symbols,∀cs∈bad r,cs.length=arity r)
    (hr : ∀r∈symbols,∀cs∈rows r,cs.length=arity r)
    (pins : List (Option ℕ)) (hp : pins.length=n) :
    (machine m xs arity bad symbols).execute o
      (programCost m n xs bad rows symbols pins+1)
      (unary n++tablesWord rows symbols++PinMachine.pinsWord pins)=
      some (unary (n*m)++unary (programCount n xs bad rows symbols pins)++
        programBody m n xs bad rows symbols pins) := by
  have h₁ := head_exec o m n xs (tablesWord rows symbols++PinMachine.pinsWord pins)
  have h₂ := tables_exec o m arity bad rows symbols hb hr (n*m) (n*xs.length) n
    (PinMachine.pinsWord pins) (rowsWord m xs 0 n).reverse
  have h₃ := pins_exec o m (n*m) (n*xs.length+tablesCount bad rows symbols) pins []
    ((tablesBody m bad rows symbols).reverse++(rowsWord m xs 0 n).reverse)
  simp only [List.append_nil,hp] at h₃
  let body := programBody m n xs bad rows symbols pins
  let count := programCount n xs bad rows symbols pins
  have h₄ := (finish_exec (n*m) count [] body o).reindex
    (Sum.inl : TemplateMachine.Tape → Tape) Sum.inl_injective
    (pinEnd [] body.reverse (n*m) count (n*m))
  have hv : extend (Sum.inl : TemplateMachine.Tape → Tape)
      (TemplateMachine.store [] [] (ones (n*m)) body.reverse [] (ones count))
      (pinEnd [] body.reverse (n*m) count (n*m))=
      pinEnd [] body.reverse (n*m) count (n*m) := by
    apply extend_eq_of_frame
    intro j; simp [pinEnd,store,Function.update]
  rw [hv] at h₄
  simp only [body,count,programBody,programCount,List.reverse_append,List.append_assoc] at h₄
  have he := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))
  have he' := he.machine (out := (.inl .out : Tape))
  simpa [machine,program,programCost,programBody,programCount,body,count,List.append_assoc,
    List.reverse_append,Sum.inl_injective.extend_apply,TemplateMachine.store] using he'

end HomHardness.SATJoint
#print axioms HomHardness.SATJoint.machine_execute
