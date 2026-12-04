import HomSATJointCost

namespace HomHardness.Blocks

theorem rowLitsWord_length (m : ℕ) (cs xs : List ℕ) :
    (rowLitsWord m cs xs).length≤rowLitsCost m cs xs := by
  induction cs generalizing xs with
  | nil => simp [rowLitsWord,rowLitsCost]
  | cons c cs ih =>
    cases xs with
    | nil => simp [rowLitsWord,rowLitsCost]
    | cons x xs =>
      have hi := ih xs
      simp only [rowLitsWord,rowLitsCost,List.length_append,HomHardness.unary,
        List.length_replicate,List.length_singleton]
      omega

theorem clausesWord_length (m : ℕ) (xs : List ℕ) (tail : Word) (bad : List (List ℕ)) :
    (clausesWord m xs bad).length≤replayCost m xs tail bad := by
  induction bad with
  | nil => simp [clausesWord,replayCost]
  | cons cs rest ih =>
    have hl := rowLitsWord_length m cs xs
    simp only [clausesWord,List.flatMap_cons,List.length_append,HomHardness.unary,
      List.length_replicate,List.length_singleton,replayCost] at *
    omega

theorem clausesWord_count (m : ℕ) (xs : List ℕ) (bad : List (List ℕ)) :
    bad.length≤(clausesWord m xs bad).length := by
  induction bad with
  | nil => simp [clausesWord]
  | cons cs rest ih =>
    simp only [clausesWord,List.flatMap_cons,List.length_append,HomHardness.unary,
      List.length_replicate,List.length_singleton,List.length_cons] at *
    omega

end HomHardness.Blocks
namespace HomHardness.RelationTableMachine
open Blocks

theorem bodyWord_length (m : ℕ) (bad rows : List (List ℕ)) (tail : Word) :
    (bodyWord m bad rows).length≤rowsCost m bad tail rows := by
  induction rows with
  | nil => simp [bodyWord,rowsCost]
  | cons xs rest ih =>
    have hl := clausesWord_length m xs (rowsWord rest++tail) bad
    simp only [bodyWord,List.flatMap_cons,List.length_append,rowsCost] at *
    omega

theorem bodyWord_count (m : ℕ) (bad rows : List (List ℕ)) :
    rows.length*bad.length≤(bodyWord m bad rows).length := by
  induction rows with
  | nil => simp [bodyWord]
  | cons xs rest ih =>
    have hl := clausesWord_count m xs bad
    simp only [bodyWord,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul] at *
    omega

end HomHardness.RelationTableMachine
namespace HomHardness.SATJoint
open Blocks TemplateMachine
variable {R : Type}

theorem tablesBody_length (m : ℕ) (bad rows : R → List (List ℕ)) (tail : Word) (symbols : List R) :
    (tablesBody m bad rows symbols).length≤tablesCost m bad rows tail symbols := by
  induction symbols with
  | nil => simp [tablesBody,tablesCost]
  | cons r rs ih =>
    have hl := RelationTableMachine.bodyWord_length m (bad r) (rows r) (tablesWord rows rs++tail)
    simp only [tablesBody,List.flatMap_cons,List.length_append,tablesCost,oneTableCost] at *
    omega

theorem tablesBody_count (m : ℕ) (bad rows : R → List (List ℕ)) (symbols : List R) :
    tablesCount bad rows symbols≤(tablesBody m bad rows symbols).length := by
  induction symbols with
  | nil => simp [tablesCount,tablesBody]
  | cons r rs ih =>
    have hl := RelationTableMachine.bodyWord_count m (bad r) (rows r)
    simp only [tablesCount,tablesBody,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] at *
    omega

theorem rowsCost_quadratic (m n : ℕ) (xs : Template) :
    rowsCost m xs 0 n≤rowBound m xs*(n+1)^2 := by
  have hr := rowsCost_bound m xs n 0
  have hm : n*m+1≤(m+1)*(n+1) := by nlinarith
  have hm' := Nat.mul_le_mul_left (templateCost 0 xs) hm
  have hz : m+xs.length+3≤(m+xs.length+3)*(n+1) := by nlinarith
  have hc : templateCost 0 xs*(n*m+1)+m+xs.length+3≤rowBound m xs*(n+1) := by
    unfold rowBound
    nlinarith only [hm',hz]
  have hmul := Nat.mul_le_mul_left (n+1) hc
  nlinarith only [hr,hmul]

def programConstant (m : ℕ) (xs : Template) (bad : R → List (List ℕ)) (symbols : List R) : ℕ :=
  3*rowBound m xs+5*tablesConstant m bad symbols+3*(12*m+20)+2*xs.length+2*m+30

theorem programCost_bound (m n : ℕ) (xs : Template) (arity : R → ℕ)
    (bad rows : R → List (List ℕ)) (symbols : List R)
    (hb : ∀r∈symbols,∀cs∈bad r,cs.length=arity r)
    (hr : ∀r∈symbols,∀cs∈rows r,cs.length=arity r)
    (pins : List (Option ℕ)) (hp : pins.length=n) (hc : ∀c∈pins,∀x∈c,x<m) :
    programCost m n xs bad rows symbols pins+1≤programConstant m xs bad symbols*
      (1+(unary n++tablesWord rows symbols++PinMachine.pinsWord pins).length)^2 := by
  let W := 1+(unary n++tablesWord rows symbols++PinMachine.pinsWord pins).length
  have hn : n+1≤W := by simp only [W,List.length_append,unary,List.length_replicate,List.length_singleton]; omega
  have hW : 1≤W^2 := by
    have hh : 1≤W := by omega
    nlinarith
  have hnW : n≤W^2 := by nlinarith only [hn,Nat.zero_le n]
  have hrows := rowsCost_quadratic m n xs
  have hpow := Nat.pow_le_pow_left hn 2
  have hrows' : rowsCost m xs 0 n≤rowBound m xs*W^2 :=
    hrows.trans (Nat.mul_le_mul_left _ hpow)
  have htables := tablesCost_bound m arity bad rows symbols hb hr (PinMachine.pinsWord pins)
  have htw : 1+(tablesWord rows symbols++PinMachine.pinsWord pins).length≤W := by
    simp only [W,List.length_append,unary,List.length_replicate,List.length_singleton]; omega
  have htables' := htables.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htw 2))
  have hpins := PinMachine.pinsCost_bound m 0 pins hc
  rw [hp] at hpins
  have hpins' : PinMachine.pinsCost m 0 pins≤(12*m+20)*W^2 := by
    have hh : (n+1)*(6*m+5*(0+n*m)+m+20)≤(12*m+20)*(n+1)^2 := by nlinarith
    exact hpins.trans (hh.trans (Nat.mul_le_mul_left _ hpow))
  have hbody₁ := rowsWord_length m xs n 0
  have hbody₂ := tablesBody_length m bad rows (PinMachine.pinsWord pins) symbols
  have hbody₃ := PinMachine.pinsBody_length m 0 pins
  have hcount := tablesBody_count m bad rows symbols
  have hpinCount := PinMachine.pinCount_bound pins
  rw [hp] at hpinCount
  have hc₁ := Nat.mul_le_mul_left xs.length hnW
  have hc₂ := Nat.mul_le_mul_left m hnW
  have h9 := Nat.mul_le_mul_left 9 hnW
  have h30 := Nat.mul_le_mul_left 30 hW
  unfold programCost programConstant headCost finishCost programCount programBody
  change _≤_ * W^2
  simp only [List.length_append]
  nlinarith only [hrows',htables',hpins',hbody₁,hbody₂,hbody₃,hcount,hpinCount,hc₁,hc₂,h9,h30]

end HomHardness.SATJoint
#print axioms HomHardness.SATJoint.programCost_bound
