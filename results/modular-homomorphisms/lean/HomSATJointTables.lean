import HomSATStageFrames

namespace HomHardness.SATJoint
open Function Blocks TemplateMachine
inductive Extra | remaining | saved | temp | dest | pinbase deriving DecidableEq,Fintype
abbrev Tape := TemplateMachine.Tape ⊕ Extra
abbrev src : Tape := .inl .input
abbrev rev : Tape := .inl .rev
abbrev clauses : Tape := .inl .clauses
abbrev counter : Tape := .inl .tmp
abbrev flag : Tape := .inl .flag
abbrev saved : Tape := .inr .saved
abbrev temp : Tape := .inr .temp

def store (input output : Word) (base h n : ℕ) : Store Tape
  | .inl t => TemplateMachine.store input [] (ones base) output [] (ones h) t
  | .inr .remaining => ones n
  | .inr _ => []

@[simp] theorem upd_src (i o w : Word) (b h n : ℕ) : update (store i o b h n) src w=store w o b h n := by
  funext j; rcases j with j|j <;> cases j <;> simp [store,src,Function.update,TemplateMachine.store]
@[simp] theorem upd_rev (i o w : Word) (b h n : ℕ) : update (store i o b h n) rev w=store i w b h n := by
  funext j; rcases j with j|j <;> cases j <;> simp [store,rev,Function.update,TemplateMachine.store]
@[simp] theorem upd_clauses (i o : Word) (b h n h' : ℕ) : update (store i o b h n) clauses (ones h')=store i o b h' n := by
  funext j; rcases j with j|j <;> cases j <;> simp [store,clauses,Function.update,TemplateMachine.store]

def tableLoc : Fin 8 → Tape
  | 0 => src | 1 => counter | 2 => flag | 3 => .inr .dest
  | 4 => rev | 5 => saved | 6 => temp | _ => .inl .out

theorem tableLoc_injective : Injective tableLoc := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [tableLoc,src,counter,flag,rev,saved,temp]

def countRows (B : ℕ) : Block Tape :=
  .preserveInput src saved temp (.scaledToken src counter flag clauses B)

def countRowsCost (B r : ℕ) (tail : Word) : ℕ :=
  5*(unary r++tail).length+2+((4*r+5+((B+2)*r+1))+
    (2*tail.length+1+(2*(unary r++tail).length+1+(2*(unary r++tail).length+1))))

theorem countRows_exec (o : Word → Option ℕ) (B r base h n : ℕ) (tail output : Word) :
    Executes o (countRows B) (store (unary r++tail) output base h n) (countRowsCost B r tail)
      (store (unary r++tail) output base (h+r*B) n) := by
  have hb := scaledToken_exec (o := o) src counter flag clauses
    (by decide) (by decide) (by decide) (by decide) B r tail
    (update (store (unary r++tail) output base h n) saved (unary r++tail))
    (by simp [src,saved,store,TemplateMachine.store])
    (by simp [counter,saved,store,TemplateMachine.store])
    (by simp [flag,saved,store,TemplateMachine.store])
  have he := preserveInput_exec src clauses saved temp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (.scaledToken src counter flag clauses B) (store (unary r++tail) output base h n)
    (unary r++tail) tail (ones (h+r*B)) (4*r+5+((B+2)*r+1))
    (by simp [src,store,TemplateMachine.store]) (by simp [saved,store]) (by simp [temp,store])
    (by simpa [src,saved,clauses,flag,counter,store,TemplateMachine.store,ones_add,Nat.add_comm] using hb)
  simpa only [countRows,countRowsCost,upd_clauses] using he

def oneTable (m k : ℕ) (bad : List (List ℕ)) : Block Tape :=
  .seq (countRows bad.length) ((RelationTableMachine.table m k bad).reindex tableLoc)

def oneTableCost (m : ℕ) (bad rows : List (List ℕ)) (tail : Word) : ℕ :=
  countRowsCost bad.length rows.length (RelationTableMachine.rowsWord rows++tail)+
    (4*rows.length+5+RelationTableMachine.rowsCost m bad tail rows)

theorem oneTable_exec (o : Word → Option ℕ) (m k base h n : ℕ) (bad rows : List (List ℕ))
    (hb : ∀cs∈bad,cs.length=k) (hr : ∀xs∈rows,xs.length=k) (tail output : Word) :
    Executes o (oneTable m k bad)
      (store (unary rows.length++RelationTableMachine.rowsWord rows++tail) output base h n)
      (oneTableCost m bad rows tail)
      (store tail ((RelationTableMachine.bodyWord m bad rows).reverse++output) base
        (h+rows.length*bad.length) n) := by
  have h₁ := countRows_exec o bad.length rows.length base h n
    (RelationTableMachine.rowsWord rows++tail) output
  have h₂ := SATStages.table_frame (o := o) tableLoc tableLoc_injective
    (store (unary rows.length++RelationTableMachine.rowsWord rows++tail) output base
      (h+rows.length*bad.length) n) m k bad rows hb hr tail output
    (by intro j; fin_cases j <;> simp [store,tableLoc,src,counter,flag,rev,saved,temp,
      TemplateMachine.store,RelationTableMachine.store])
  simp only [tableLoc,upd_src,upd_rev,List.append_assoc] at h₂
  simpa [oneTable,oneTableCost,List.append_assoc] using Executes.seq h₁ h₂

variable {R : Type}

def tables (m : ℕ) (arity : R → ℕ) (bad : R → List (List ℕ)) : List R → Block Tape
  | [] => .skip
  | r::rs => .seq (oneTable m (arity r) (bad r)) (tables m arity bad rs)

def tablesWord (rows : R → List (List ℕ)) (symbols : List R) : Word :=
  symbols.flatMap fun r => unary (rows r).length++RelationTableMachine.rowsWord (rows r)

def tablesBody (m : ℕ) (bad rows : R → List (List ℕ)) (symbols : List R) : Word :=
  symbols.flatMap fun r => RelationTableMachine.bodyWord m (bad r) (rows r)

def tablesCount (bad rows : R → List (List ℕ)) (symbols : List R) : ℕ :=
  (symbols.map fun r => (rows r).length*(bad r).length).sum

def tablesCost (m : ℕ) (bad rows : R → List (List ℕ)) (tail : Word) : List R → ℕ
  | [] => 1
  | r::rs => oneTableCost m (bad r) (rows r) (tablesWord rows rs++tail)+tablesCost m bad rows tail rs

theorem tables_exec (o : Word → Option ℕ) (m : ℕ) (arity : R → ℕ) (bad rows : R → List (List ℕ))
    (symbols : List R) (hb : ∀r∈symbols,∀cs∈bad r,cs.length=arity r)
    (hr : ∀r∈symbols,∀xs∈rows r,xs.length=arity r) (base h n : ℕ) (tail output : Word) :
    Executes o (tables m arity bad symbols) (store (tablesWord rows symbols++tail) output base h n)
      (tablesCost m bad rows tail symbols)
      (store tail ((tablesBody m bad rows symbols).reverse++output) base
        (h+tablesCount bad rows symbols) n) := by
  induction symbols generalizing h output with
  | nil => simpa [tables,tablesWord,tablesBody,tablesCount,tablesCost] using
      Executes.skip (o := o) (store tail output base h n)
  | cons r rs ih =>
    have h₁ := oneTable_exec o m (arity r) base h n (bad r) (rows r)
      (hb r (by simp)) (hr r (by simp)) (tablesWord rows rs++tail) output
    have h₂ := ih (fun z hz => hb z (by simp [hz])) (fun z hz => hr z (by simp [hz]))
      (h+(rows r).length*(bad r).length) ((RelationTableMachine.bodyWord m (bad r) (rows r)).reverse++output)
    simpa [tables,tablesWord,tablesBody,tablesCost,tablesCount,List.append_assoc,List.reverse_append,Nat.add_assoc]
      using Executes.seq h₁ h₂

end HomHardness.SATJoint
#print axioms HomHardness.SATJoint.tables_exec
