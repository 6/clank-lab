import HomParityMachine
namespace HomPhysicalParity
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalSweep

theorem coverRows_code_length (rs:List (Fin 2→Fin n)) :
    ((coverRows rs).flatMap rowCode).length ≤4*(rs.flatMap rowCode).length := by
  induction rs with
  | nil=>simp [coverRows]
  | cons r rs ih=>
    have he:coverRows (r::rs)=coverRows rs++[first r,second r] := by
      simp [coverRows,List.flatMap_append]
    rw [he]
    simp only [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] at *
    simp only [HomGraphRowScan.rowCode_pair,List.length_append,unary,List.length_replicate,
      List.length_cons,List.length_nil] at *
    simp only [first,second,liftVertex,ite_true,show (1:Fin 2)≠0 by decide,
      if_false,Bool.false_eq_true,if_false] at *
    omega

theorem rowsCost_le (rs:List (Fin 2→Fin n)) :
    rowsCost rs≤(44*n+34)*rs.length+1 := by
  induction rs with
  | nil=>simp [rowsCost]
  | cons r rs ih=>
    have h0:=(r 0).isLt
    have h1:=(r 1).isLt
    simp only [rowsCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

theorem cost_cubic {h:ℕ} (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) :
    cost g a≤1000*(1+(g.encode [()]).length)^3 := by
  let L:ℕ:=(g.encode [()]).length
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let suffix:=rs.flatMap rowCode++tail
  have hc:g.encode [()]=unary n++(unary rs.length++suffix) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,n,rs,tail,suffix,List.append_assoc]
  have hL:L=n+1+(rs.length+1+suffix.length) := by
    dsimp [L]; rw [hc]; simp [unary]; omega
  have hn:n≤L := by omega
  have hm:rs.length≤L := by omega
  have hs:suffix.length≤L := by omega
  have ht:tail.length≤L := by dsimp [suffix] at hs; simp only [List.length_append] at hs; omega
  have hrow:(rs.flatMap rowCode).length≤L := by
    dsimp [suffix] at hs; simp only [List.length_append] at hs; omega
  have ha:a.val≤L := Nat.le_trans (Nat.le_of_lt a.isLt) hn
  have hnm:=Nat.mul_le_mul hn hm
  have hcover:=coverRows_code_length rs
  have hscan:=Undirected.scanCost_le (coverRows rs)
  rw [coverRows_length] at hscan
  have hp:Undirected.tailPassCost (coverRows rs) []+1≤168*L^2+116*L+7 := by
    simp only [Undirected.tailPassCost,List.append_nil,List.length_nil,coverRows_length]
    nlinarith
  have hprod:=Nat.mul_le_mul hn hp
  have hr:=rowsCost_le rs
  change (4*(2*a.val)+5)+(5*L+2)+(4*n+5)+(4*rs.length+5)+
    (10*n+4)+rowsCost rs+(2*tail.length+1)+(7*(2*n)+10*(2*a.val)+12)+
    ((2*n)*(Undirected.tailPassCost (coverRows rs) []+1)+1)+1≤_
  nlinarith [Nat.zero_le (L^3)]

theorem machine_cubic (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) :
    machine.execute o (1000*(1+(g.encode [()]).length)^3)
      (unary (2*a.val)++g.encode [()])=some (result (g.query.rows ()) a) := by
  have hh:=machine.execute_mono o (cost g a)
    (1000*(1+(g.encode [()]).length)^3-cost g a) _ _ (machine_encode o g a)
  rwa [Nat.add_sub_of_le (cost_cubic g a)] at hh
end HomPhysicalParity
#print axioms HomPhysicalParity.machine_cubic
