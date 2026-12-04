import HomSATBodyCost
import HomRelationTableCode

namespace HomHardness.SATJoint
open HomTransfer HomExplicitSAT TemplateMachine RelationTableMachine

def bodyEncode {n : ℕ} (cs : List (List (Fin n × Bool))) : Word :=
  cs.flatMap fun c => unary c.length++c.flatMap fun lit => unary lit.1.val++[lit.2]

@[simp] theorem bodyEncode_append {n : ℕ} (a b : List (List (Fin n × Bool))) :
    bodyEncode (a++b)=bodyEncode a++bodyEncode b := by simp [bodyEncode]

theorem block_body (n m : ℕ) (xs : FinTemplate m) :
    bodyEncode (blockCNF n m xs).clauses=rowsWord m (natTemplate xs) 0 n := by
  have h := blockCNF_encode n m xs
  simp only [CNF.encode,resultWord] at h
  have hl : (blockCNF n m xs).clauses.length=n*xs.length := by simp [blockCNF]
  rw [hl,natTemplate_length] at h
  exact List.append_cancel_left h

theorem table_body {k n m : ℕ} (bad : List (Fin k → Fin m)) (rows : List (Fin k → Fin n)) :
    bodyEncode (tableCNF bad rows).clauses=bodyWord m (bad.map natRow) (rows.map natRow) := by
  have h := tableCNF_encode bad rows
  have hl : (tableCNF bad rows).clauses.length=rows.length*bad.length := by
    simp [tableCNF]
  simp only [CNF.encode,hl] at h
  exact List.append_cancel_left h

variable {σ : Signature.{0}} {n m : ℕ}
def natBad (bad : ∀r,List (Row σ r m)) (r : σ.Symbol) := (bad r).map natRow
def natRows (rows : ∀r,List (Row σ r n)) (r : σ.Symbol) := (rows r).map natRow

def relClauses (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) : List (List (Fin (n*m) × Bool)) :=
  symbols.flatMap fun r => (tableCNF (bad r) (rows r)).clauses

theorem relations_body (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) :
    bodyEncode (relClauses symbols rows bad)=tablesBody m (natBad bad) (natRows rows) symbols := by
  unfold bodyEncode relClauses tablesBody
  rw [List.flatMap_assoc]
  apply congrArg (List.flatMap · symbols)
  funext r
  exact table_body (bad r) (rows r)

def pinClauses (pr : Fin n → Option (Fin m)) : List (List (Fin (n*m) × Bool)) :=
  (List.ofFn fun x => match pr x with
    | none => []
    | some c => [[(finProdFinEquiv (x,c),true)]]).flatten

def natPins (pr : Fin n → Option (Fin m)) : List (Option ℕ) :=
  List.ofFn fun x => (pr x).map Fin.val

theorem pinsBody_ofFn (m k n : ℕ) (pr : Fin n → Option ℕ) :
    PinMachine.pinsBody m k (List.ofFn pr)=
      (List.ofFn fun x => match pr x with
        | none => []
        | some c => unary 1++unary (k+x.val*m+c)++[true]).flatten := by
  induction n generalizing k with
  | zero => simp [PinMachine.pinsBody]
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,PinMachine.pinsBody]
    rw [ih]
    congr 1
    · cases pr 0 <;> simp [PinMachine.pinClause,PinMachine.clauseWord]
    · apply congrArg List.flatten; apply congrArg List.ofFn; funext x
      cases pr x.succ <;> simp [Fin.val_succ,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem pins_body (pr : Fin n → Option (Fin m)) :
    bodyEncode (pinClauses pr)=PinMachine.pinsBody m 0 (natPins pr) := by
  rw [natPins,pinsBody_ofFn]
  unfold pinClauses bodyEncode
  rw [List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  cases h : pr x <;> simp [h,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem pins_count (pr : Fin n → Option (Fin m)) :
    (pinClauses pr).length=((natPins pr).map PinMachine.pinCount).sum := by
  simp only [pinClauses,natPins,List.length_flatten,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext x
  cases h : pr x <;> simp [h,PinMachine.pinCount]

def compileJoint (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) (pr : Fin n → Option (Fin m)) : CNF :=
  let positive : List (List (Fin (n*m) × Bool)) := (blockCNF n m (oneHot m)).clauses
  ⟨n*m,positive++relClauses (n := n) (m := m) symbols rows bad++pinClauses pr⟩

theorem joint_accepts (symbols : List σ.Symbol) (rows : ∀r,List (Row σ r n))
    (bad : ∀r,List (Row σ r m)) (pr : Fin n → Option (Fin m)) (v : Fin (n*m) → Bool) :
    (compileJoint symbols rows bad pr).accepts v=(compile symbols rows bad (explicitPins pr)).accepts v := by
  simp only [compileJoint,CNF.accepts,List.all_append]
  change (((blockCNF n m (oneHot m)).accepts v &&
    (relClauses symbols rows bad).all (fun c => c.any (fun lit => v lit.1 == lit.2))) &&
    (pinClauses pr).all (fun c => c.any (fun lit => v lit.1 == lit.2))) = _
  rw [oneHot_compile_accepts rows bad]
  apply Bool.eq_iff_iff.mpr
  simp [compile,CNF.accepts,relClauses,tableCNF,pinClauses,explicitPins,
    List.all_flatMap,List.all_flatten]
  simp only [and_assoc]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  cases h : pr x <;> simp [h]

end HomHardness.SATJoint
