import HomPinClauseMachine
import HomTemplateCNF
import HomBlockFrame

namespace HomHardness.SATStages
open Function Blocks
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

theorem table_frame (e : RelationTableMachine.Tape → T) (he : Injective e) (s : Store T)
    (m k : ℕ) (bad rows : List (List ℕ)) (hb : ∀cs∈bad,cs.length=k)
    (hr : ∀xs∈rows,xs.length=k) (tail output : Word)
    (hs : ∀j,s (e j)=RelationTableMachine.store (unary rows.length++RelationTableMachine.rowsWord rows++tail) output [] j) :
    Executes o ((RelationTableMachine.table m k bad).reindex e) s
      (4*rows.length+5+RelationTableMachine.rowsCost m bad tail rows)
      (update (update s (e 0) tail) (e 4) ((RelationTableMachine.bodyWord m bad rows).reverse++output)) := by
  have h := (RelationTableMachine.table_exec o m k bad rows hb hr tail output).reindex e he s
  have hv : RelationTableMachine.store tail ((RelationTableMachine.bodyWord m bad rows).reverse++output) []=
      update (update (RelationTableMachine.store (unary rows.length++RelationTableMachine.rowsWord rows++tail) output []) 0 tail)
        4 ((RelationTableMachine.bodyWord m bad rows).reverse++output) := by simp
  rw [hv,←extend_update e he,←extend_update e he,extend_eq_of_frame e s _ hs] at h
  exact h

theorem pins_frame (e : PinMachine.Tape → T) (he : Injective e) (s : Store T)
    (m base h : ℕ) (pins : List (Option ℕ)) (tail output : Word)
    (hs : ∀j,s (e j)=PinMachine.store (PinMachine.pinsWord pins++tail) output base h pins.length j) :
    Executes o ((PinMachine.loopBlock m).reindex e) s (PinMachine.pinsCost m base pins)
      (update (update (update (update (update s (e 0) tail) (e 4)
        ((PinMachine.pinsBody m base pins).reverse++output)) (e 5)
          (TemplateMachine.ones (base+pins.length*m))) (e 6)
          (TemplateMachine.ones (h+(pins.map PinMachine.pinCount).sum))) (e 7) []) := by
  have h' := (PinMachine.loop_exec o m base h pins tail output).reindex e he s
  have hv : PinMachine.store tail ((PinMachine.pinsBody m base pins).reverse++output)
      (base+pins.length*m) (h+(pins.map PinMachine.pinCount).sum) 0=
      update (update (update (update (update
        (PinMachine.store (PinMachine.pinsWord pins++tail) output base h pins.length) 0 tail) 4
        ((PinMachine.pinsBody m base pins).reverse++output)) 5
        (TemplateMachine.ones (base+pins.length*m))) 6
        (TemplateMachine.ones (h+(pins.map PinMachine.pinCount).sum))) 7 [] := by
    funext j; fin_cases j <;> simp [PinMachine.store,Function.update,TemplateMachine.ones]
  rw [hv] at h'
  repeat rw [←extend_update e he] at h'
  rw [extend_eq_of_frame e s _ hs] at h'
  exact h'

theorem templates_frame (e : TemplateMachine.Tape → T) (he : Injective e) (s : Store T)
    (m : ℕ) (xs : TemplateMachine.Template) (n k h : ℕ) (input output target : Word)
    (hs : ∀j,s (e j)=TemplateMachine.store input (TemplateMachine.ones n) (TemplateMachine.ones k)
      output target (TemplateMachine.ones h) j) :
    Executes o ((TemplateMachine.loopBlock m xs).reindex e) s (TemplateMachine.rowsCost m xs k n)
      (update (update (update (update s (e .count) []) (e .base) (TemplateMachine.ones (k+n*m)))
        (e .rev) ((TemplateMachine.rowsWord m xs k n).reverse++output)) (e .clauses)
        (TemplateMachine.ones (h+n*xs.length))) := by
  have h' := (TemplateMachine.rows_exec m xs n k h input output target o).reindex e he s
  have hv : TemplateMachine.store input [] (TemplateMachine.ones (k+n*m))
      ((TemplateMachine.rowsWord m xs k n).reverse++output) target (TemplateMachine.ones (h+n*xs.length))=
      update (update (update (update (TemplateMachine.store input (TemplateMachine.ones n)
        (TemplateMachine.ones k) output target (TemplateMachine.ones h)) .count []) .base
        (TemplateMachine.ones (k+n*m))) .rev ((TemplateMachine.rowsWord m xs k n).reverse++output)) .clauses
        (TemplateMachine.ones (h+n*xs.length)) := by simp
  rw [hv] at h'
  repeat rw [←extend_update e he] at h'
  rw [extend_eq_of_frame e s _ hs] at h'
  exact h'

end HomHardness.SATStages
#print axioms HomHardness.SATStages.table_frame
#print axioms HomHardness.SATStages.pins_frame
#print axioms HomHardness.SATStages.templates_frame
