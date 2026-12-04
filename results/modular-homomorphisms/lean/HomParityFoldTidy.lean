import HomFoldWorkspace
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity Function
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
def trash:List (Fin 21):=(List.finRange 21).filter (·≠16)
def tidyParityFold (F:Transition q h) (r:Fin q):Block (Fin 21):=
  .seq (parityFold F r) (clear trash)
theorem trash_length:trash.length=20:=by decide
theorem mem_trash (i:Fin 21):i∈trash↔i≠16:=by simp[trash]
theorem tidyParityFold_exec (o:Word→Option ℕ) (F:Transition q h)
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) (r:Fin q):
    ∃time≤(200*q+50*h+50000)*(1+(g.encode [()]).length)^3,
      Executes o (tidyParityFold F r)
        (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) time
        (update (fun _=>[]) 16 (unary ((items g a).foldl (advance F) r).val)):=by
  obtain ⟨t,ht,ho⟩:=parityFold_exec o F g a r
  let input:=unary (2*a.val)++g.encode [()]
  let s:Store (Fin 21):=update (fun _=>[]) 1 input
  let time:=cost g a-1+(r.val+2+componentCost F g a r)
  have hb:∀i,(t i).length≤ input.length+time:=by
    intro i
    have hh:=ht.tape_bound (NoAsk.parityFold F r) i
    have hs:(s i).length≤ input.length:=by
      by_cases hi:i=1 <;> simp[s,hi]
    exact hh.trans (Nat.add_le_add_right hs _)
  obtain ⟨ct,hct,hc⟩:=clear_exec o trash t (input.length+time) (by intro i _;exact hb i)
  have hout:cleared trash t=update (fun _=>[]) 16 (unary ((items g a).foldl (advance F) r).val):=by
    funext i
    by_cases hi:i=16
    · subst i;simpa[cleared,mem_trash] using ho
    · simp[cleared,mem_trash,hi]
  rw[hout] at hc
  refine ⟨time+ct,?_,Executes.seq ht hc⟩
  have htime:=parityFold_cost F g a r
  have ha:a.val≤(g.encode [()]).length:=by
    have hv:g.query.vertices≤(g.encode [()]).length:=by
      simp only[Pins.encode,Input.encode,codeRows,tableCode,List.length_append,unary,
        List.length_replicate,List.length_cons,List.length_nil]
      omega
    omega
  have hin:input.length≤3*(g.encode [()]).length+1:=by
    simp only[input,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have hpow:1+(g.encode [()]).length≤(1+(g.encode [()]).length)^3:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  have hh:1≤(1+(g.encode [()]).length)^3:=by
    calc 1=1^3:=by norm_num
         _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
  rw[trash_length] at hct
  dsimp[time] at *
  nlinarith
end HomPhysicalFold
#print axioms HomPhysicalFold.tidyParityFold_exec
