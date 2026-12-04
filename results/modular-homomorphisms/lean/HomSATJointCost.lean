import HomSATJointProgram
import HomRelationTableBound

namespace HomHardness.SATJoint
open Blocks TemplateMachine

theorem countRowsCost_bound (B r : ℕ) (tail : Word) :
    countRowsCost B r tail ≤ (B+30)*(1+(unary r++tail).length)^2 := by
  have hn : r≤(unary r++tail).length := by simp [unary]
  have ht : tail.length≤(unary r++tail).length := by simp
  unfold countRowsCost
  nlinarith only [hn,ht,Nat.zero_le B,Nat.zero_le ((unary r++tail).length),
    Nat.zero_le (B*((unary r++tail).length)^2)]

def oneTableConstant (m : ℕ) (bad : List (List ℕ)) : ℕ :=
  bad.length+30+(relationConstant m bad+12)

theorem oneTableCost_bound (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀cs∈bad,cs.length=k) (hr : ∀xs∈rows,xs.length=k) (tail : Word) :
    oneTableCost m bad rows tail ≤ oneTableConstant m bad*
      (1+(unary rows.length++RelationTableMachine.rowsWord rows++tail).length)^2 := by
  have hc := countRowsCost_bound bad.length rows.length (RelationTableMachine.rowsWord rows++tail)
  have ht := RelationTableMachine.tableCost_bound m k bad rows hb hr tail
  unfold oneTableCost oneTableConstant
  simp only [List.append_assoc] at *
  nlinarith only [hc,ht]

variable {R : Type}
def tablesConstant (m : ℕ) (bad : R → List (List ℕ)) (symbols : List R) : ℕ :=
  (symbols.map fun r => oneTableConstant m (bad r)).sum+1

theorem tablesCost_bound (m : ℕ) (arity : R → ℕ) (bad rows : R → List (List ℕ))
    (symbols : List R) (hb : ∀r∈symbols,∀cs∈bad r,cs.length=arity r)
    (hr : ∀r∈symbols,∀cs∈rows r,cs.length=arity r) (tail : Word) :
    tablesCost m bad rows tail symbols ≤ tablesConstant m bad symbols*
      (1+(tablesWord rows symbols++tail).length)^2 := by
  induction symbols with
  | nil => simp [tablesCost,tablesConstant,tablesWord]; nlinarith [Nat.zero_le tail.length]
  | cons r rs ih =>
    have hi := ih (fun z hz => hb z (by simp [hz])) (fun z hz => hr z (by simp [hz]))
    have ho := oneTableCost_bound m (arity r) (bad r) (rows r)
      (hb r (by simp)) (hr r (by simp)) (tablesWord rows rs++tail)
    have hw : 1+(tablesWord rows rs++tail).length≤1+(tablesWord rows (r::rs)++tail).length := by
      simp [tablesWord,List.length_append]; omega
    have hm := Nat.mul_le_mul_left (tablesConstant m bad rs) (Nat.pow_le_pow_left hw 2)
    have hi' := hi.trans hm
    have ho' : oneTableCost m (bad r) (rows r) (tablesWord rows rs++tail) ≤
        oneTableConstant m (bad r)*(1+(tablesWord rows (r::rs)++tail).length)^2 := by
      simpa only [tablesWord,List.flatMap_cons,List.append_assoc] using ho
    simp only [tablesCost,tablesConstant,List.map_cons,List.sum_cons] at *
    nlinarith only [ho',hi']

end HomHardness.SATJoint

namespace HomHardness.PinMachine
open HomHardness.TemplateMachine

theorem pinCost_bound (base m : ℕ) (c : Option ℕ) (hc : ∀x∈c,x<m) :
    pinCost base c ≤ 6*m+5*base+15 := by
  cases c with
  | none => simp [pinCost]
  | some c => have hh := hc c (by simp); simp [pinCost]; omega

theorem pinsCost_bound (m base : ℕ) (pins : List (Option ℕ))
    (hc : ∀c∈pins,∀x∈c,x<m) :
    pinsCost m base pins ≤ (pins.length+1)*(6*m+5*(base+pins.length*m)+m+20) := by
  induction pins generalizing base with
  | nil => simp [pinsCost]
  | cons c cs ih =>
    have hi := ih (base+m) (fun z hz => hc z (by simp [hz]))
    have hp := pinCost_bound base m c (hc c (by simp))
    simp only [pinsCost,List.length_cons] at *
    nlinarith only [hi,hp]

theorem pinClause_length (base : ℕ) (c : Option ℕ) :
    (pinClause base c).length≤pinCost base c := by
  cases c <;> simp [pinClause,pinCost,clauseWord,HomHardness.unary]; omega

theorem pinsBody_length (m base : ℕ) (pins : List (Option ℕ)) :
    (pinsBody m base pins).length≤pinsCost m base pins := by
  induction pins generalizing base with
  | nil => simp [pinsBody,pinsCost]
  | cons c cs ih =>
    have hi := ih (base+m)
    have hp := pinClause_length base c
    simp only [pinsBody,List.length_append,pinsCost]
    omega

theorem pinCount_bound (pins : List (Option ℕ)) :
    (pins.map pinCount).sum≤pins.length := by
  induction pins with
  | nil => simp
  | cons c cs ih => cases c <;> simp [pinCount] at * <;> omega

end HomHardness.PinMachine
#print axioms HomHardness.SATJoint.tablesCost_bound
#print axioms HomHardness.PinMachine.pinsCost_bound
