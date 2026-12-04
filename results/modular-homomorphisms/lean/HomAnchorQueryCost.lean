import HomAnchorQueryExec

/-! Uniform bounds for each pass of a fixed anchor machine. -/
namespace HomAnchorAssembler
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomDenseNumbering HomAnchorDense
open HomQueryTables HomAnchorTables
variable {sig : Signature.{0}} {n h : ℕ}

def inputSize (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (symbols : List sig.Symbol) :=
  ((sourcePins S pins).encode symbols).length

theorem size_eq (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (symbols : List sig.Symbol) :
    inputSize S pins symbols=n+1+(codeRows symbols (sourceIn S).rows).length+(pinTail pins).length := by
  simp [inputSize,sourcePins,Pins.encode,Input.encode,sourceIn,unary,pinTail,Nat.add_assoc]
  omega

def firstConstant (symbols : List sig.Symbol) := 50+HomDigitLabels.QueryMachine.tablesConstant 0 symbols
def dictConstant (h : ℕ) := 7*h+12
def setupConstant (h : ℕ) (symbols : List sig.Symbol) :=
  firstConstant symbols+3*dictConstant h+3*h+24

theorem split_le (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (symbols : List sig.Symbol) :
    splitFuel S pins symbols ≤ firstConstant symbols*(inputSize S pins symbols+1)^2 := by
  have he := HomDigitLabels.QueryMachine.physical_query_cost (sourceIn S)
    (HomZeroSplit.emptyGuess n) symbols (pinTail pins)
  simpa only [splitFuel,firstConstant,inputSize,sourcePins,HomRelCode.Pins.encode,List.length_append,
    Nat.mul_zero,Nat.zero_add] using he

theorem dict_le (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (symbols : List sig.Symbol) :
    dictFuel pins F ≤ dictConstant h*(inputSize S pins symbols+1)^2 := by
  let N := inputSize S pins symbols
  have hn : n≤N := by dsimp [N]; rw [size_eq]; omega
  calc
    _ ≤ n*(5*(h+n)+2*h+6)+1 := HomAnchorMachine.physical_dictionary_cost pins F
    _ ≤ N*(5*(h+N)+2*h+6)+1 := by gcongr
    _ ≤ dictConstant h*(N+1)^2 := by dsimp [dictConstant]; ring_nf; omega

theorem dict_word_le (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :
    (wordDict pins F).length ≤ dictFuel pins F := by
  have he := tape_length (make_dict (o := fun _ => none) pins F []) dout
  change (wordDict pins F).reverse.length≤0+dictFuel pins F at he
  simpa only [List.length_reverse,Nat.zero_add] using he

theorem total_le (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :
    total pins F ≤ h+n := by
  have hh := representatives_length (hostEdges F)
  have h₁ : (freeVertices pins).length≤n := by
    unfold freeVertices
    exact (List.length_filter_le ..).trans List.length_finRange.le
  exact Nat.add_le_add hh h₁

theorem prefix_le (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h)))
    (symbols : List sig.Symbol) :
    prefixFuel S pins F symbols ≤ setupConstant h symbols*(inputSize S pins symbols+1)^2 := by
  let N := inputSize S pins symbols
  let P := (N+1)^2
  have hp : 1≤P := by change 0 < (N+1)^2; positivity
  have hN : N≤P := by dsimp [P]; ring_nf; omega
  have hpins : (pinTail pins).length≤N := by dsimp [N]; rw [size_eq]; omega
  have hword : ((sourceIn S).encode symbols).length≤N := by
    change _ ≤ (((sourceIn S).encode symbols)++pinTail pins).length
    simp
  have hhost : hostCount F≤h := representatives_length (hostEdges F)
  have ht : total pins F ≤h+N := (total_le pins F).trans
    (Nat.add_le_add_left (by dsimp [N]; rw [size_eq]; omega) _)
  have hh : h≤h*P := by simpa using Nat.mul_le_mul_left h hp
  have hd : dictFuel pins F≤dictConstant h*P := dict_le S pins F symbols
  have hw := (dict_word_le pins F).trans hd
  have hs : splitFuel S pins symbols≤firstConstant symbols*P := split_le S pins symbols
  change _ ≤ setupConstant h symbols*P
  unfold prefixFuel setupConstant
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 3]
  omega

def relationConstant (T : Rows sig h) (F : Finset (Finset (Fin h))) (r : sig.Symbol) :=
  sig.arity r*38+11+((T r).length+(hostWord T F r).length+10)
def scheduleConstant (T : Rows sig h) (F : Finset (Finset (Fin h))) : List sig.Symbol → ℕ
  | [] => 1
  | r::rs => relationConstant T F r+scheduleConstant T F rs

theorem work_le (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) (N : ℕ)
    (hN : (codeRows symbols (sourceIn S).rows).length≤N) :
    work S T pins F symbols ≤ scheduleConstant T F symbols*((N+1)*((wordDict pins F).length+1)) := by
  let d := (wordDict pins F).length
  induction symbols with
  | nil =>
    simp only [work,scheduleConstant,Nat.one_mul]
    change 0 < (N+1)*((wordDict pins F).length+1)
    positivity
  | cons r rs ih =>
    have hl : (tableCode ((S r).map Vector.get)).length+
        (codeRows rs (sourceIn S).rows).length≤N := by simpa [codeRows,sourceIn] using hN
    have hr : (lists (S r)).length≤N := by
      simp only [tableCode,List.length_append,unary,List.length_replicate,List.length_map,
        List.length_singleton] at hl
      simp only [lists,List.length_map]
      omega
    have hTail := ih (by omega)
    have ht := HomAnchorRowMap.table_cost (sig.arity r) (T r).length (hostWord T F r)
      (freeLabel pins F) (lists (S r)) (lists_length _)
    let v := sig.arity r*38+11
    let b := (T r).length+(hostWord T F r).length+10
    have hc : sig.arity r*(22*d+16)+11≤v*(d+1) := by
      dsimp [v]; ring_nf; omega
    have hm := Nat.mul_le_mul hr hc
    have h₁ : N*(v*(d+1))≤v*((N+1)*(d+1)) := by ring_nf; omega
    have h₂ : b≤b*((N+1)*(d+1)) := by
      exact (Nat.mul_one b).symm.le.trans (Nat.mul_le_mul_left _ (show 0 < (N+1)*(d+1) by positivity))
    have hb : HomAnchorRowMap.tableFuel (T r).length (hostWord T F r)
        (freeLabel pins F) (lists (S r))≤relationConstant T F r*((N+1)*(d+1)) := by
      change _ ≤ (v+b)*_
      rw [Nat.add_mul]
      change _ ≤ (lists (S r)).length*(sig.arity r*(22*d+16)+11)+
        (T r).length+(hostWord T F r).length+10 at ht
      have ht' : HomAnchorRowMap.tableFuel (T r).length (hostWord T F r) (freeLabel pins F) (lists (S r)) ≤
          (lists (S r)).length*(sig.arity r*(22*d+16)+11)+b := by simpa only [b,Nat.add_assoc] using ht
      exact ht'.trans (Nat.add_le_add (hm.trans h₁) h₂)
    simpa only [work,scheduleConstant,Nat.add_mul] using Nat.add_le_add hb hTail

end HomAnchorAssembler
#print axioms HomAnchorAssembler.prefix_le
#print axioms HomAnchorAssembler.work_le
