import HomRelationTableMachine

namespace HomHardness.Blocks
open HomHardness.TemplateMachine

theorem consumeCost_eq (xs : List ℕ) : consumeCost xs=6*(rowWord xs).length+1 := by
  induction xs with
  | nil => simp [consumeCost,rowWord]
  | cons x xs ih =>
    simp only [consumeCost,List.map_cons,List.sum_cons] at *
    simp only [rowWord,List.flatMap_cons,List.length_append,unary,List.length_replicate,List.length_singleton] at *
    omega

def clauseConstant (m : ℕ) (cs : List ℕ) : ℕ := 3*m+cs.sum+cs.length+30

theorem replayCost_bound (m : ℕ) (xs : List ℕ) (tail : Word) (bad : List (List ℕ))
    (hlen : ∀ cs∈bad, xs.length=cs.length) :
    replayCost m xs tail bad ≤
      (bad.map (clauseConstant m)).sum*((rowWord xs++tail).length+1)+1 := by
  induction bad with
  | nil => simp [replayCost]
  | cons cs rest ih =>
    have hi := ih (fun z hz => hlen z (by simp [hz]))
    have hc := rowLitsCost_bound m cs xs (hlen cs (by simp))
    have hw : (rowWord xs).length ≤ (rowWord xs++tail).length := by simp
    have ht : tail.length ≤ (rowWord xs++tail).length := by simp
    have hc' : rowLitsCost m cs xs ≤ (3*m+10+cs.sum)*(rowWord xs++tail).length+1 :=
      hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) 1)
    simp only [replayCost,List.map_cons,List.sum_cons]
    unfold clauseConstant at *
    nlinarith only [hi,hc',ht,Nat.zero_le (cs.length*(rowWord xs++tail).length)]

def relationConstant (m : ℕ) (bad : List (List ℕ)) : ℕ :=
  (bad.map (clauseConstant m)).sum+8

theorem relationCost_bound (m : ℕ) (xs : List ℕ) (tail : Word) (bad : List (List ℕ))
    (hlen : ∀ cs∈bad, xs.length=cs.length) :
    replayCost m xs tail bad+consumeCost xs ≤ relationConstant m bad*((rowWord xs++tail).length+1) := by
  have hr := replayCost_bound m xs tail bad hlen
  have hw : (rowWord xs).length ≤ (rowWord xs++tail).length := by simp
  rw [consumeCost_eq]
  unfold relationConstant
  nlinarith only [hr,hw]

end HomHardness.Blocks

namespace HomHardness.RelationTableMachine
open HomHardness.Blocks

theorem rowsCost_bound (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail : Word) :
    rowsCost m bad tail rows ≤ rows.length*(relationConstant m bad*((rowsWord rows++tail).length+1)+1)+1 := by
  induction rows with
  | nil => simp [rowsCost]
  | cons xs rest ih =>
    have hi := ih (fun z hz => hr z (by simp [hz]))
    have hx := relationCost_bound m xs (rowsWord rest++tail) bad
      (fun cs hcs => (hr xs (by simp)).trans (hb cs hcs).symm)
    have hw : (rowsWord rest++tail).length ≤ (rowsWord (xs::rest)++tail).length := by
      simp [rowsWord]
    have hm := Nat.mul_le_mul_left (relationConstant m bad) (Nat.add_le_add_right hw 1)
    have hi' : rowsCost m bad tail rest ≤
        rest.length*(relationConstant m bad*((rowsWord (xs::rest)++tail).length+1)+1)+1 :=
      hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1)) 1)
    have hw' : rowWord xs++(rowsWord rest++tail)=rowsWord (xs::rest)++tail := by
      simp [rowsWord,List.append_assoc]
    rw [hw'] at hx
    simp only [rowsCost,List.length_cons]
    nlinarith only [hi',hx]

theorem tableCost_bound (m k : ℕ) (bad rows : List (List ℕ))
    (hb : ∀ cs∈bad, cs.length=k) (hr : ∀ xs∈rows, xs.length=k) (tail : Word) :
    4*rows.length+5+rowsCost m bad tail rows+1 ≤
      (relationConstant m bad+12)*(1+(unary rows.length++rowsWord rows++tail).length)^2 := by
  have hi := rowsCost_bound m k bad rows hb hr tail
  let W := (unary rows.length++rowsWord rows++tail).length
  have hn : rows.length ≤ W := by simp only [W,List.length_append,unary,List.length_replicate,List.length_singleton]; omega
  have hw : (rowsWord rows++tail).length ≤ W := by simp only [W,List.length_append,unary,List.length_replicate,List.length_singleton]; omega
  have hmono := Nat.mul_le_mul_left (relationConstant m bad) (Nat.add_le_add_right hw 1)
  have hm := Nat.mul_le_mul hn (Nat.add_le_add_right hmono 1)
  have hi' : rowsCost m bad tail rows ≤ W*(relationConstant m bad*(W+1)+1)+1 :=
    hi.trans (Nat.add_le_add_right hm 1)
  change 4*rows.length+5+rowsCost m bad tail rows+1 ≤ (relationConstant m bad+12)*(1+W)^2
  nlinarith only [hi',hn,Nat.zero_le (relationConstant m bad),Nat.zero_le W]

end HomHardness.RelationTableMachine
#print axioms HomHardness.RelationTableMachine.tableCost_bound
