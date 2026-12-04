import HomParityRootCounter
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity HomPhysicalRoot Function
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def checkBank (i:Fin 6):Fin 21:=![0,15,16,17,18,19] i
theorem checkBank_inj:Injective checkBank:=by decide
def badRoot (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):Bool:=
  ((result (g.query.rows ()) a).take (2*a.val)).contains true
def leastFlag:Block (Fin 21):=.seq (algorithm.reindex parityBank) (rootCheck.reindex checkBank)
theorem leastFlag_noAsk:NoAsk leastFlag:=by
  exact ⟨NoAsk.reindex _ _ NoAsk.algorithm,NoAsk.reindex _ _ (by repeat constructor)⟩
theorem leastFlag_exec (o:Word→Option ℕ) (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):
    ∃time≤cost g a-1+22*g.query.vertices+3,∃t:Store (Fin 21),
      Executes o leastFlag (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) time t ∧
      t 16=flagWord (badRoot g a):=by
  obtain ⟨v,hv,h0,h5,h15⟩:=algorithm_encode_counter o g a
  let s:Store (Fin 21):=update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])
  let w:Store (Fin 21):=extend parityBank v s
  have hp:=hv.reindex parityBank parityBank_inj s
  have hinit:extend parityBank (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) s=s:=by
    apply extend_eq_of_frame
    intro i
    by_cases hi:i=1
    · subst i;rfl
    · have he:parityBank i≠1:=by
        intro hh;apply hi;exact Fin.ext (show i.val=1 from congrArg (fun x:Fin 21=>x.val) hh)
      simp[s,hi,he]
  rw[hinit] at hp
  have hw0:w 0=result (g.query.rows ()) a:=by
    change extend parityBank v s (parityBank 0)=_
    simpa[parityBank_inj.extend_apply] using h0
  have hw15:w 15=List.replicate (2*a.val) true:=by
    change extend parityBank v s (parityBank 15)=_
    simpa[parityBank_inj.extend_apply] using h15
  have hblank (j:Fin 21) (hj:16≤j.val):w j=[]:=by
    change extend parityBank v s j=[]
    rw[extend_apply' _ _ _ (by
      rintro ⟨i,hi⟩
      have hh:=congrArg (fun x:Fin 21=>x.val) hi
      have hn:=i.isLt;dsimp[parityBank] at hh;omega)]
    have he:j≠1:=by intro he;subst j;norm_num at hj
    simp[s,he]
  let left:=(result (g.query.rows ()) a).take (2*a.val)
  let tail:=(result (g.query.rows ()) a).drop (2*a.val)
  have ha:2*a.val≤(result (g.query.rows ()) a).length:=by
    rw[result_length];have hh:=a.isLt;omega
  have hlen:left.length=2*a.val:=by simp[left,List.length_take,Nat.min_eq_left ha]
  obtain ⟨ct,hct,hc⟩:=rootCheck_exec o left tail (w∘checkBank)
    (by simpa[checkBank,left,tail] using hw0)
    (by simpa[checkBank,hlen] using hw15)
    (by simpa[checkBank] using hblank 16 (by decide))
    (by simpa[checkBank] using hblank 18 (by decide))
    (by simpa[checkBank] using hblank 19 (by decide))
  have hcf:=hc.reindex checkBank checkBank_inj w
  rw[extend_eq_of_frame checkBank w (w∘checkBank) (fun _=>rfl)] at hcf
  have he:=Executes.seq hp hcf
  refine ⟨_,?_,_,by simpa[leastFlag] using he,?_⟩
  · have hh:(left++tail).length=2*g.query.vertices:=by simp[left,tail,result_length]
    rw[hh,hlen] at hct
    have hn:=a.isLt
    omega
  · change extend checkBank _ w (checkBank 2)=_
    simp[checkBank_inj.extend_apply,badRoot,left]
def tidyLeast:Block (Fin 21):=.seq leastFlag (clear trash)
theorem tidyLeast_exec (o:Word→Option ℕ) (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):
    ∃time≤50000*(1+(g.encode [()]).length)^3,
      Executes o tidyLeast (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) time
        (update (fun _=>[]) 16 (flagWord (badRoot g a))):=by
  obtain ⟨time,ht,t,he,ho⟩:=leastFlag_exec o g a
  let input:=unary (2*a.val)++g.encode [()]
  have hb:∀i,(t i).length≤ input.length+time:=by
    intro i
    have hh:=he.tape_bound leastFlag_noAsk i
    have hs:(update (fun _=>[]) 1 input i).length≤ input.length:=by
      by_cases hi:i=1
      · subst i;simp
      · simp[hi]
    exact hh.trans (Nat.add_le_add_right hs _)
  obtain ⟨ct,hct,hc⟩:=clear_exec o trash t (input.length+time) (by intro i _;exact hb i)
  have hout:cleared trash t=update (fun _=>[]) 16 (flagWord (badRoot g a)):=by
    funext i
    by_cases hi:i=16
    · subst i;simpa[cleared,mem_trash] using ho
    · simp[cleared,mem_trash,hi]
  rw[hout] at hc
  refine ⟨time+ct,?_,Executes.seq he hc⟩
  have hp:=cost_cubic g a
  have hn:g.query.vertices≤(g.encode [()]).length:=by
    simp only[Pins.encode,Input.encode,codeRows,tableCode,List.length_append,unary,
      List.length_replicate,List.length_cons,List.length_nil];omega
  have ha:=a.isLt
  have hin:input.length≤3*(g.encode [()]).length+1:=by
    simp only[input,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil];omega
  have hpow:1+(g.encode [()]).length≤(1+(g.encode [()]).length)^3:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  have hh:1≤(1+(g.encode [()]).length)^3:=by
    calc 1=1^3:=by norm_num
         _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
  have hsub:cost g a-1≤cost g a:=Nat.sub_le _ _
  rw[trash_length] at hct
  nlinarith
end HomPhysicalFold
#print axioms HomPhysicalFold.tidyLeast_exec
