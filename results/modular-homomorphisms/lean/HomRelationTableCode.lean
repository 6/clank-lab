import HomRelationTableBound
import HomRelCode

namespace HomHardness.RelationTableMachine
open Function Blocks

noncomputable def machine (m k : ℕ) (bad : List (List ℕ)) : Machine := (table m k bad).machine 0 4

theorem machine_execute (o : Word → Option ℕ) (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail : Word) :
    (machine m k bad).execute o (4*rows.length+5+rowsCost m bad tail rows+1)
      (unary rows.length++rowsWord rows++tail)=some (bodyWord m bad rows).reverse := by
  have hs : store (unary rows.length++rowsWord rows++tail) [] []=
      update (fun _ => []) (0 : Tape) (unary rows.length++rowsWord rows++tail) := by
    funext j; fin_cases j <;> simp [store,Function.update]
  have he := table_exec o m k bad rows hb hr tail []
  rw [hs] at he
  simpa [machine] using he.machine

theorem machine_poly (o : Word → Option ℕ) (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail : Word) :
    (machine m k bad).execute o
      ((relationConstant m bad+12)*(1+(unary rows.length++rowsWord rows++tail).length)^2)
      (unary rows.length++rowsWord rows++tail)=some (bodyWord m bad rows).reverse := by
  have h := machine_execute o m k bad rows hb hr tail
  have hbnd := tableCost_bound m k bad rows hb hr tail
  have hh := (machine m k bad).execute_mono o (4*rows.length+5+rowsCost m bad tail rows+1)
    ((relationConstant m bad+12)*(1+(unary rows.length++rowsWord rows++tail).length)^2-
      (4*rows.length+5+rowsCost m bad tail rows+1)) _ _ h
  rw [Nat.add_sub_of_le hbnd] at hh
  exact hh

def natRow {k n : ℕ} (x : Fin k → Fin n) : List ℕ := List.ofFn fun i => (x i).val

def tableCNF {k n m : ℕ} (bad : List (Fin k → Fin m)) (rows : List (Fin k → Fin n)) : CNF :=
  ⟨n*m,rows.flatMap fun x => bad.map fun c => List.ofFn fun i => (finProdFinEquiv (x i,c i),false)⟩

theorem rowsWord_standard {k n : ℕ} (rows : List (Fin k → Fin n)) :
    rowsWord (rows.map natRow)=rows.flatMap HomRelCode.rowCode := by
  simp only [rowsWord,List.flatMap_map,natRow,rowWord_standard]

theorem tableCNF_encode {k n m : ℕ} (bad : List (Fin k → Fin m)) (rows : List (Fin k → Fin n)) :
    (tableCNF bad rows).encode=unary (n*m)++unary (rows.length*bad.length)++
      bodyWord m (bad.map natRow) (rows.map natRow) := by
  have hl : (rows.flatMap fun x => bad.map fun c =>
      List.ofFn fun i => (finProdFinEquiv (x i,c i),false)).length=rows.length*bad.length := by
    induction rows with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp only [CNF.encode,tableCNF,hl]
  congr 1
  simp only [bodyWord,clausesWord,List.flatMap_map,List.map_map,Function.comp_def]
  simp only [List.flatMap_assoc,List.flatMap_map]
  congr 1
  funext x
  congr 1
  funext c
  simpa [natRow,List.flatMap_def,List.map_ofFn,Function.comp_def,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using (rowClause_standard c x).symm

/-- Physical relational-table compiler on the literal standard counted row-list
encoding. The result is the reversed body of a genuine finite CNF; the other
stages must still prepend its two headers and combine its clauses with one-hot
and pins. -/
theorem standard_table_machine {k n m : ℕ} (bad : List (Fin k → Fin m))
    (rows : List (Fin k → Fin n)) (tail : Word) (o : Word → Option ℕ) :
    (machine m k (bad.map natRow)).execute o
      ((relationConstant m (bad.map natRow)+12)*
        (1+(HomRelCode.tableCode rows++tail).length)^2)
      (HomRelCode.tableCode rows++tail)=
        some (bodyWord m (bad.map natRow) (rows.map natRow)).reverse := by
  have hh := machine_poly o m k (bad.map natRow) (rows.map natRow)
    (by intro cs hcs; obtain ⟨c,_,rfl⟩:=List.mem_map.mp hcs; simp [natRow])
    (by intro xs hxs; obtain ⟨x,_,rfl⟩:=List.mem_map.mp hxs; simp [natRow]) tail
  simpa only [List.length_map,rowsWord_standard,HomRelCode.tableCode,List.append_assoc] using hh

end HomHardness.RelationTableMachine
#print axioms HomHardness.RelationTableMachine.standard_table_machine
#print axioms HomHardness.RelationTableMachine.tableCNF_encode
