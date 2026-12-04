import HomPinRelabel
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace HomPinRelabel
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function
theorem pinsCost_le {h:ℕ} (noneWord:Word) (emit:Fin h→Word) (L:ℕ)
    (hn:noneWord.length≤L) (he:∀v,(emit v).length≤L) (ps:List (Option (Fin h))) :
    pinsCost noneWord emit ps ≤ (h+L+4)*ps.length+1 := by
  induction ps with
  | nil => simp [pinsCost]
  | cons p ps ih =>
    have hp : pinCost noneWord emit p+1≤h+L+4 := by
      cases p with
      | none => simp only [pinCost] <;> omega
      | some v => have hv:=v.isLt; have hh:=he v; simp only [pinCost] <;> omega
    simp only [pinsCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

theorem tokCost_le (xs:List ℕ) : tokCost xs≤11*(toks xs).length+1 := by
 induction xs with
 | nil=>simp [tokCost,toks]
 | cons n xs ih=>simp [tokCost,toks,unary] at * <;> omega
theorem rowCost_le {k n:ℕ} (rs:List (Fin k→Fin n)) :
 rowCost rs≤11*(rs.flatMap rowCode).length+2*rs.length+1 := by
 induction rs with
 | nil=>simp [rowCost]
 | cons r rs ih=>
  have h:=tokCost_le (List.ofFn (fun i=>(r i).val))
  simp only [toks_row] at h
  simp only [rowCost,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons] at *
  omega
theorem tableCost_le {k n:ℕ} (rs:List (Fin k→Fin n)) : tableCost rs≤11*(tableCode rs).length := by
 have h:=rowCost_le rs
 simp [tableCost,tableCode,unary] at *
 omega
theorem tablesCost_le {σ:Signature.{0}} {n:ℕ} (symbols:List σ.Symbol) (rows:∀r,List (Row σ r n)) :
 tablesCost symbols rows≤11*(codeRows symbols rows).length+1 := by
 induction symbols with
 | nil=>simp [tablesCost,codeRows]
 | cons r rs ih=>
  have h:=tableCost_le (rows r)
  simp only [tablesCost,codeRows,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
  omega
variable {σ:Signature.{0}} {h k:ℕ}
theorem mapped_pins_length (f:Fin h→Fin k) (ps:List (Option (Fin h))) :
 (pinWords f ps).length≤(k+2)*ps.length := by
 induction ps with
 | nil=>simp [pinWords]
 | cons p ps ih=>
  have hp:(optCode (p.map f)).length≤k+2 := by
   cases p with
   | none=>simp [optCode]
   | some v=>have hv:=(f v).isLt; simp [optCode,vertexCode,unary] <;> omega
  simp only [pinWords,List.flatMap_cons,List.length_append,List.length_cons] at *
  nlinarith

theorem fuel_le (symbols:List σ.Symbol) (f:Fin h→Fin k) (x:Pins σ h) :
 fuel symbols f x≤(h+3*k+50)*(1+(x.encode symbols).length) := by
 let L:=(x.encode symbols).length
 have hn:x.query.vertices≤L := by
  simp [L,Pins.encode,Input.encode,unary] <;> omega
 have hr:(codeRows symbols x.query.rows).length≤L := by
  simp [L,Pins.encode,Input.encode,unary] <;> omega
 have ht:=tablesCost_le symbols x.query.rows
 have hp:=pinsCost_le [false] (fun v=>(optCode (some (f v))).reverse) (k+2)
  (by simp) (fun v=>by have hv:=(f v).isLt; simp [optCode,vertexCode,unary] <;> omega) (List.ofFn x.fixAt)
 simp only [List.length_ofFn] at hp
 have he:((relabel f x).encode symbols).length≤(k+3)*L := by
  have hm:=mapped_pins_length f (List.ofFn x.fixAt)
  have hword : (pinWords f (List.ofFn x.fixAt))=
    (List.ofFn (fun v=>(x.fixAt v).map f)).flatMap optCode := by
   simpa only [pinWords,List.flatMap_map,Function.comp_def] using
    congrArg (List.flatMap optCode) (List.map_ofFn x.fixAt (Option.map f))
  rw [hword] at hm
  simp only [List.length_ofFn] at hm
  have hpre:(x.query.encode symbols).length≤L := by simp [L,Pins.encode]
  change (x.query.encode symbols++_).length≤_
  simp only [List.length_append]
  change (x.query.encode symbols).length+
   ((List.ofFn (fun v=>(x.fixAt v).map f)).flatMap optCode).length≤_
  nlinarith
 unfold fuel
 nlinarith

theorem polyWordMap (symbols:List σ.Symbol) (f:Fin h→Fin k) :
 PolyWordMap (Pins.encode symbols) (Pins.encode symbols) (relabel f) := by
 refine ⟨machine symbols f,h+3*k+50,1,?_⟩
 intro x
 have he:=machine_encode (fun _=>none) symbols f x
 have hb:=fuel_le symbols f x
 have hm:=(machine symbols f).execute_mono (fun _=>none) (fuel symbols f x)
  ((h+3*k+50)*(1+(x.encode symbols).length)-fuel symbols f x) _ _ he
 simpa only [pow_one,Nat.add_sub_of_le hb] using hm

theorem polyTuringLe_of_value_law (symbols:List σ.Symbol) (hs:∀r,r∈symbols)
 (badH:∀r,List (Row σ r h)) (badK:∀r,List (Row σ r k)) (p:ℕ)
 (f:Fin h→Fin k)
 (hv:∀x,(pinnedProblem symbols badK p).value (relabel f x)=
  (pinnedProblem symbols badH p).value x) :
 PolyTuringLe (pinnedProblem symbols badH p) (pinnedProblem symbols badK p) :=
 polyTuringLe_of_polyWordMap _ _ (prefix_injective (pins_prefix symbols hs))
  (relabel f) hv (polyWordMap symbols f)
end HomPinRelabel
#print axioms HomPinRelabel.polyWordMap
#print axioms HomPinRelabel.polyTuringLe_of_value_law
