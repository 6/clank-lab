import HomRelationRowMachine

namespace HomHardness.RelationTableMachine
open Function Blocks HomHardness.TemplateMachine
abbrev Tape := Fin 8

def loc : Fin 7 → Tape := fun i => ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
theorem loc_injective : Function.Injective loc := by intro i j h; exact Fin.ext (show i.val=j.val from congrArg (fun x : Tape => x.val) h)

@[simp] theorem loc_zero : loc 0=(0 : Tape) := rfl
@[simp] theorem loc_four : loc 4=(4 : Tape) := rfl

def store (input output count : Word) : Store Tape :=
  fun j => if j=0 then input else if j=4 then output else if j=7 then count else []
@[simp] theorem store_input (i o c : Word) : store i o c 0=i := by simp [store]
@[simp] theorem store_output (i o c : Word) : store i o c 4=o := by simp [store]
@[simp] theorem store_count (i o c : Word) : store i o c 7=c := by simp [store]
@[simp] theorem store_other (i o c : Word) (j : Tape) (h₀ : j≠0) (h₄ : j≠4) (h₇ : j≠7) :
    store i o c j=[] := by simp [store,h₀,h₄,h₇]
@[simp] theorem store_loc (i o c : Word) (j : Fin 7) : store i o c (loc j)=
    if j=0 then i else if j=4 then o else [] := by
  fin_cases j <;> simp [loc,store]
@[simp] theorem update_input (i o c w : Word) : update (store i o c) 0 w=store w o c := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_output (i o c w : Word) : update (store i o c) 4 w=store i w c := by
  funext j; fin_cases j <;> simp [store,Function.update]
@[simp] theorem update_count (i o c w : Word) : update (store i o c) 7 w=store i o w := by
  funext j; fin_cases j <;> simp [store,Function.update]

def rowsWord (rows : List (List ℕ)) : Word := rows.flatMap rowWord

def bodyWord (m : ℕ) (bad : List (List ℕ)) (rows : List (List ℕ)) : Word :=
  rows.flatMap fun xs => clausesWord m xs bad

def rowsCost (m : ℕ) (bad : List (List ℕ)) (tail : Word) : List (List ℕ) → ℕ
  | [] => 1
  | xs::rest => 1+(replayCost m xs (rowsWord rest++tail) bad+consumeCost xs+
      rowsCost m bad tail rest)

def tableLoop (m k : ℕ) (bad : List (List ℕ)) : Block Tape :=
  .loop 7 .skip (.relationRow loc m k bad)

theorem loop_exec (o : Word → Option ℕ) (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail output : Word) :
    Executes o (tableLoop m k bad) (store (rowsWord rows++tail) output (ones rows.length))
      (rowsCost m bad tail rows) (store tail ((bodyWord m bad rows).reverse++output) []) := by
  induction rows generalizing output with
  | nil => exact Executes.done (by simp [rowsWord,ones])
  | cons xs rest ih =>
    have hx : xs.length=k := hr xs (by simp)
    have h₁ := relationRow_exec (o := o) loc loc_injective m xs (rowsWord rest++tail) bad
      (fun cs hcs => hx.trans (hb cs hcs).symm)
      (store (rowsWord (xs::rest)++tail) output (ones rest.length))
      (by simp [rowsWord,List.append_assoc]) (by simp) (by simp) (by simp) (by simp) (by simp)
    have h₁' : Executes o (.relationRow loc m k bad)
        (store (rowsWord (xs::rest)++tail) output (ones rest.length))
        (replayCost m xs (rowsWord rest++tail) bad+consumeCost xs)
        (store (rowsWord rest++tail) ((clausesWord m xs bad).reverse++output) (ones rest.length)) := by
      simpa only [hx,loc_zero,loc_four,store_output,update_input,update_output] using h₁
    have h₂ := ih (fun z hz => hr z (by simp [hz])) ((clausesWord m xs bad).reverse++output)
    have he := Executes.loopOne (a := Block.skip) (t := (7 : Tape))
      (s := store (rowsWord (xs::rest)++tail) output (ones (xs::rest).length)) (w := ones rest.length)
      (by simp [ones,List.replicate_succ])
      (by simpa only [update_count] using h₁') h₂
    simpa [tableLoop,rowsCost,bodyWord,List.reverse_append,List.append_assoc] using he

def table (m k : ℕ) (bad : List (List ℕ)) : Block Tape :=
  .seq (.token 0 7 2) (tableLoop m k bad)

theorem table_exec (o : Word → Option ℕ) (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail output : Word) :
    Executes o (table m k bad) (store (unary rows.length++rowsWord rows++tail) output [])
      (4*rows.length+5+rowsCost m bad tail rows)
      (store tail ((bodyWord m bad rows).reverse++output) []) := by
  have h₁ := token_exec (o := o) (0 : Tape) 7 2 (by decide) (by decide) (by decide)
    rows.length (rowsWord rows++tail) (store (unary rows.length++rowsWord rows++tail) output [])
    (by simp [List.append_assoc]) (by simp [store])
  have h₂ := loop_exec o m k bad rows hb hr tail output
  have h₁' : Executes o (Block.token (0 : Tape) 7 2)
      (store (unary rows.length++rowsWord rows++tail) output [])
      (4*rows.length+5) (store (rowsWord rows++tail) output (ones rows.length)) := by
    simpa [ones] using h₁
  exact Executes.seq h₁' h₂

end HomHardness.RelationTableMachine
#print axioms HomHardness.RelationTableMachine.table_exec
