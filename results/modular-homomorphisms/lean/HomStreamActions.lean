import HomStream

namespace HomHardness.Stream
open HomBoundedExpr

noncomputable local instance (T : Type) : DecidableEq T := Classical.decEq T

variable {S : Type} [Fintype S] {b M : ℕ}

noncomputable abbrev updateCount (S : Type) [Fintype S] := Fintype.card (S→S)
noncomputable abbrev askCount (S : Type) [Fintype S] (b : ℕ) := Fintype.card (S→Val b→S)

noncomputable def allUpdates (i : Fin (updateCount S)) : S→S :=
  (Fintype.equivFin (S→S)).symm i
noncomputable def allAsks (i : Fin (askCount S b)) : S→Val b→S :=
  (Fintype.equivFin (S→Val b→S)).symm i

noncomputable def ofAction : Action S Word b → Cmd (updateCount S) (askCount S b)
  | .update f => .update (Fintype.equivFin (S→S) f)
  | .ask q f => .ask (Fintype.equivFin (S→Val b→S) f) q

noncomputable def actionCmds (xs : List (Action S Word b)) :
    List (Cmd (updateCount S) (askCount S b)) := xs.map ofAction

noncomputable def actionWire (xs : List (Action S Word b)) : Word := encode (actionCmds xs)

noncomputable def actionMachine (lookup : S→Fin (M+1)) (initial : S) : Machine :=
  machine (b:=b) allUpdates allAsks lookup initial

theorem eval_actionCmds (values : Word→Val b) (s : S) (xs : List (Action S Word b)) :
    eval allUpdates allAsks values s (actionCmds xs)=Action.execute values s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | update f => simpa [eval,actionCmds,Action.execute,Cmd.eval,Action.run,ofAction,allUpdates]
        using (ih (f s))
    | ask q f => simpa [eval,actionCmds,Action.execute,Cmd.eval,Action.run,ofAction,allAsks]
        using (ih (f s (values q)))

theorem work_actionCmds (xs : List (Action S Word b)) :
    work (actionCmds xs)=(xs.map (Action.cost List.length)).sum := by
  unfold work actionCmds
  simp only [List.map_map]
  congr 2
  funext c
  cases c <;> rfl

theorem actionWire_length_le (xs : List (Action S Word b)) :
    (actionWire xs).length≤(updateCount S+askCount S b+3)*
      (xs.map (Action.cost List.length)).sum := by
  simpa only [actionWire,work_actionCmds] using encode_length_le (actionCmds xs)

theorem actionMachine_execute (lookup : S→Fin (M+1)) (initial : S)
    (o : Word→Option ℕ) (values : Word→Val b) (xs : List (Action S Word b))
    (ho:∀ q f, Action.ask q f ∈ xs → o q=some (values q).val) :
    (actionMachine (b:=b) lookup initial).execute o
      ((updateCount S+askCount S b+b+8)*(actionWire xs).length+M+3) (actionWire xs)=
      some (unary (lookup (Action.execute values initial xs)).val) := by
  have hv:Valid o values (actionCmds xs) := by
    intro i q h
    obtain ⟨c,hc,he⟩:=List.mem_map.mp h
    cases c with
    | update f => simp [ofAction] at he
    | ask q' f =>
      have hq:q'=q := by cases he; rfl
      subst q'
      exact ho q f hc
  simpa only [actionMachine,actionWire,eval_actionCmds] using
    machine_execute allUpdates allAsks lookup o values (actionCmds xs) initial hv

theorem actionMachine_execute_work (lookup : S→Fin (M+1)) (initial : S)
    (o : Word→Option ℕ) (values : Word→Val b) (xs : List (Action S Word b))
    (ho:∀ q f, Action.ask q f ∈ xs → o q=some (values q).val) :
    (actionMachine (b:=b) lookup initial).execute o
      ((updateCount S+askCount S b+b+8)*(updateCount S+askCount S b+3)*
        (xs.map (Action.cost List.length)).sum+M+3) (actionWire xs)=
      some (unary (lookup (Action.execute values initial xs)).val) := by
  have hle:=Nat.mul_le_mul_left (updateCount S+askCount S b+b+8) (actionWire_length_le xs)
  let small:=(updateCount S+askCount S b+b+8)*(actionWire xs).length+M+3
  let big:=(updateCount S+askCount S b+b+8)*(updateCount S+askCount S b+3)*
    (xs.map (Action.cost List.length)).sum+M+3
  have hb:small≤big := by dsimp [small,big]; rw [Nat.mul_assoc]; omega
  have hr:=(actionMachine (b:=b) lookup initial).execute_mono o small (big-small) (actionWire xs) _
    (actionMachine_execute lookup initial o values xs ho)
  simpa only [Nat.add_sub_of_le hb] using hr

/-- The register-bank expression compiler now runs on the literal oracle machine.
Only the written oracle words occur in its stream. -/
theorem emit_machine_execute (e : Expr Word b) (k j : ℕ) (hj:j+e.extra≤k)
    (initial : Expr.Bank k b) (o : Word→Option ℕ) (values : Word→Val b)
    (ho:∀ q f, Action.ask q f ∈ e.emit k j → o q=some (values q).val) :
    (actionMachine (b:=b) (fun s:Expr.Bank k b => s (Expr.reg k j)) initial).execute o
      ((updateCount (Expr.Bank k b)+askCount (Expr.Bank k b) b+b+8)*
        (actionWire (e.emit k j)).length+b+3) (actionWire (e.emit k j))=
      some (unary (e.eval values).val) := by
  have hr:=actionMachine_execute (fun s:Expr.Bank k b => s (Expr.reg k j)) initial
    o values (e.emit k j) ho
  have hv:Action.execute values initial (e.emit k j) (Expr.reg k j)=e.eval values :=
    (e.emit_correct values k j hj initial).1
  simpa only [hv] using hr

theorem emit_wire_length_le (e : Expr Word b) (k j : ℕ) :
    (actionWire (e.emit k j)).length≤
      (updateCount (Expr.Bank k b)+askCount (Expr.Bank k b) b+3)*e.work List.length := by
  simpa only [Expr.emit_cost] using actionWire_length_le (e.emit k j)

end HomHardness.Stream

#print axioms HomHardness.Stream.machine_execute
#print axioms HomHardness.Stream.actionMachine_execute
#print axioms HomHardness.Stream.actionMachine_execute_work
#print axioms HomHardness.Stream.emit_machine_execute
#print axioms HomHardness.Stream.emit_wire_length_le
