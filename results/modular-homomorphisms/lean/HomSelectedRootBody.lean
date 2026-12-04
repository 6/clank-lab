import HomLeastFlag
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity HomPhysicalRoot Function
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def rootFlag:Block (Fin 27):=
  .seq (.copy 21 1 23) (.seq (.push 1 false) (.seq (.copy 22 1 23)
    (tidyLeast.reindex callBank)))
theorem rootFlag_exec (o:Word→Option ℕ) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (s:Store (Fin 27))
    (hp:∀i:Fin 21,s (callBank i)=[])
    (hi:s 21=g.encode [()]) (hn:s 22=List.replicate (2*a.val) true) (ht:s 23=[]):
    ∃time≤51000*(1+(g.encode [()]).length)^3,
      Executes o rootFlag s time (update s 16 (flagWord (badRoot g a))):=by
  let s₁:=update s 1 (g.encode [()])
  let s₂:=update s₁ 1 (false::g.encode [()])
  let s₃:=update s₂ 1 (unary (2*a.val)++g.encode [()])
  have hs1:s 1=[]:=by simpa[callBank] using hp 1
  have h₁:Executes o (.copy (21:Fin 27) 1 23) s (5*(g.encode [()]).length+2) s₁:=by
    simpa[s₁,hi,hs1,callBank] using
      copy_exec (o:=o) (21:Fin 27) 1 23 (by decide) (by decide) (by decide) s ht
  have h₂:Executes o (.push (1:Fin 27) false) s₁ 1 s₂:=by
    simpa[s₂,s₁] using Executes.push (o:=o) (1:Fin 27) false s₁
  have h₃:Executes o (.copy (22:Fin 27) 1 23) s₂ (5*(2*a.val)+2) s₃:=by
    simpa[s₃,s₂,s₁,hn,ht,unary,List.append_assoc] using
      copy_exec (o:=o) (22:Fin 27) 1 23 (by decide) (by decide) (by decide) s₂
        (by simp[s₂,s₁,ht])
  obtain ⟨ct,hct,hc⟩:=tidyLeast_exec o g a
  have hcf:=hc.reindex callBank callBank_inj s₃
  have hs:extend callBank
      (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) s₃=s₃:=by
    apply extend_eq_of_frame
    intro i
    by_cases hh:i=1
    · subst i;simp[s₃,callBank]
    · have he:callBank i≠1:=by
        intro hx
        apply hh;exact Fin.ext (show i.val=1 from congrArg (fun x:Fin 27=>x.val) hx)
      simp[s₃,s₂,s₁,he,hh,hp]
  rw[hs] at hcf
  let s₄:=update s 16 (flagWord (badRoot g a))
  have hout:extend callBank
      (update (fun _=>[]) 16 (flagWord (badRoot g a))) s₃=s₄:=by
    funext j
    by_cases hj:j.val<21
    · let i:Fin 21:=⟨j.val,hj⟩
      have he:callBank i=j:=Fin.ext rfl
      rw[←he,callBank_inj.extend_apply]
      by_cases hh:i=16
      · rw[hh];change _=s₄ 16;simp[s₄]
      · have hi:callBank i≠16:=by
          intro hx;apply hh;exact Fin.ext (show i.val=16 from congrArg (fun x:Fin 27=>x.val) hx)
        simp[s₄,hh,hi,hp]
    · have hnot:¬∃i,callBank i=j:=by
        rintro ⟨i,he⟩
        have hh:=congrArg (fun x:Fin 27=>x.val) he
        have hn:=i.isLt
        dsimp[callBank] at hh
        omega
      rw[extend_apply' _ _ _ hnot]
      have h1:j≠1:=by intro he;subst j;exact hj (by decide)
      have h16:j≠16:=by intro he;subst j;exact hj (by decide)
      simp[s₃,s₂,s₁,s₄,h1,h16]
  rw[hout] at hcf
  have he:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ hcf))
  refine ⟨_,?_,by simpa[rootFlag,s₄] using he⟩
  have ha:a.val≤(g.encode [()]).length:=by
    have hn:g.query.vertices≤(g.encode [()]).length:=by
      simp only[Pins.encode,Input.encode,codeRows,tableCode,List.length_append,unary,
        List.length_replicate,List.length_cons,List.length_nil];omega
    omega
  have hpow:1+(g.encode [()]).length≤(1+(g.encode [()]).length)^3:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  nlinarith
def nextRoot:Block (Fin 27):=.seq (.push 22 true) (.push 22 true)
def selectedBody (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z):Block (Fin 27):=
  .seq rootFlag (.branch 16 (rootBody F r G) .skip nextRoot)
def selectedAdvance (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z)
    (g:Pins simpleGraphSignature h) (v:Fin z) (a:Fin g.query.vertices):Fin z:=
  if badRoot g a then v else rootAdvance F r G g v a
theorem selectedBody_exec (o:Word→Option ℕ) (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (v:Fin z) (s:Store (Fin 27))
    (hp:∀i:Fin 21,s (callBank i)=[])
    (hi:s 21=g.encode [()]) (hn:s 22=List.replicate (2*a.val) true)
    (ht:s 23=[]) (hv:s 24=unary v.val):
    ∃time≤(210*q+50*h+2*z+104000)*(1+(g.encode [()]).length)^3,
      Executes o (selectedBody F r G) s time
        (update (update s 24 (unary (selectedAdvance F r G g v a).val))
          22 (List.replicate (2*(a.val+1)) true)):=by
  obtain ⟨ft,hft,hf⟩:=rootFlag_exec o g a s hp hi hn ht
  have hs16:s 16=[]:=by simpa[callBank] using hp 16
  have hs16clean:update s 16 []=s:=by
    funext j;by_cases hj:j=16
    · subst j;simp[hs16]
    · simp[hj]
  have hs24clean:update s 24 (unary v.val)=s:=by
    funext j;by_cases hj:j=24
    · subst j;simp[hv]
    · simp[hj]
  have hh:1≤(1+(g.encode [()]).length)^3:=by
    calc 1=1^3:=by norm_num
         _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
  cases hb:badRoot g a with
  | false=>
    have hf':Executes o rootFlag s ft s:=by simpa[hb,flagWord,hs16clean] using hf
    obtain ⟨bt,hbt,he⟩:=rootBody_exec o F r G g a v s hp hi hn ht hv
    have hx:=Executes.seq hf' (Executes.empty (a:=rootBody F r G)
      (b:=Block.skip) (c:=nextRoot) hs16 he)
    refine ⟨_,?_,by simpa[selectedBody,selectedAdvance,hb,rootAdvance] using hx⟩
    nlinarith
  | true=>
    let u:=update s 16 [true]
    have hf':Executes o rootFlag s ft u:=by simpa[u,hb,flagWord] using hf
    have hc:update u 16 []=s:=by simp[u,hs16]
    have hp:=Executes.seq (Executes.push (o:=o) (22:Fin 27) true s)
      (Executes.push (o:=o) (22:Fin 27) true _)
    have hend:update (update s 22 (true::s 22)) 22 (true::(true::s 22))=
        update s 22 (List.replicate (2*(a.val+1)) true):=by
      simp[hn,show 2*(a.val+1)=2*a.val+2 by omega,List.replicate_succ]
    simp only[update_self] at hp
    rw[hend] at hp
    have he:Executes o (.branch (16:Fin 27) (rootBody F r G) .skip nextRoot) u 3
        (update s 22 (List.replicate (2*(a.val+1)) true)):=by
      have hx:=Executes.one (o:=o) (a:=rootBody F r G) (b:=Block.skip)
        (show u 16=true::[] by simp[u])
        (show Executes o nextRoot (update u 16 []) 2 _ by simpa[nextRoot,hc] using hp)
      simpa using hx
    refine ⟨ft+3,?_,?_⟩
    · nlinarith
    · simpa[selectedBody,selectedAdvance,hb,hs24clean] using Executes.seq hf' he
end HomPhysicalFold
#print axioms HomPhysicalFold.selectedBody_exec
