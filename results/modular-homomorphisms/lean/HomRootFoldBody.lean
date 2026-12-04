import HomParityFoldTidy
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity Function
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def callBank (i:Fin 21):Fin 27:=⟨i.val,by omega⟩
theorem callBank_inj:Injective callBank:=by
  intro i j hh
  exact Fin.ext (show i.val=j.val from congrArg (fun x:Fin 27=>x.val) hh)
def combine (G:Fin z→Fin q→Fin z):Block (Fin 27):=
  choose 24 (List.ofFn fun a:Fin z=>
    choose 16 (List.ofFn fun b:Fin q=>Block.literal 24 (unary (G a b).val)))
def rootBody (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z):Block (Fin 27):=
  .seq (.copy 21 1 23) (.seq (.push 1 false) (.seq (.copy 22 1 23)
    (.seq ((tidyParityFold F r).reindex callBank)
      (.seq (combine G) (.seq (.push 22 true) (.push 22 true))))))
theorem combine_exec (o:Word→Option ℕ) (G:Fin z→Fin q→Fin z)
    (a:Fin z) (b:Fin q) (s:Store (Fin 27))
    (ha:s 24=unary a.val) (hb:s 16=unary b.val):
    Executes o (combine G) s (a.val+1+(b.val+1+((G a b).val+2)))
      (update (update s 16 []) 24 (unary (G a b).val)):=by
  let cs:=List.ofFn fun b:Fin q=>Block.literal (24:Fin 27) (unary (G a b).val)
  let u:=update s 24 []
  have hinner:Executes o (choose 16 cs) u
      (b.val+1+((G a b).val+2)) (update (update s 16 []) 24 (unary (G a b).val)):=by
    have he:=literal_exec (o:=o) (update u 16 []) (24:Fin 27) (unary (G a b).val)
    have h:=choose_exec o (16:Fin 27) cs
      ⟨b.val,by simp[cs]⟩ [] u _ ((G a b).val+2)
      (by simpa[u] using hb)
      (by simpa[cs,u,unary] using he)
    convert h using 1
    funext j
    fin_cases j <;> simp[u,unary]
  have h:=choose_exec o (24:Fin 27)
    (List.ofFn fun a:Fin z=>choose (16:Fin 27)
      (List.ofFn fun b:Fin q=>Block.literal (24:Fin 27) (unary (G a b).val)))
    ⟨a.val,by simp⟩ [] s _ (b.val+1+((G a b).val+2))
    (by simpa using ha) (by simpa[cs,u] using hinner)
  simpa[combine] using h

theorem rootBody_exec (o:Word→Option ℕ) (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (v:Fin z) (s:Store (Fin 27))
    (hp:∀i:Fin 21,s (callBank i)=[])
    (hi:s 21=g.encode [()]) (hn:s 22=List.replicate (2*a.val) true)
    (ht:s 23=[]) (hv:s 24=unary v.val):
    ∃time≤(210*q+50*h+2*z+52000)*(1+(g.encode [()]).length)^3,
      Executes o (rootBody F r G) s time
        (update (update s 24 (unary (G v ((items g a).foldl (advance F) r)).val))
          22 (List.replicate (2*(a.val+1)) true)):=by
  let b:Fin q:=(items g a).foldl (advance F) r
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
  obtain ⟨ct,hct,hc⟩:=tidyParityFold_exec o F g a r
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
  let s₄:=update s 16 (unary b.val)
  have hout:extend callBank
      (update (fun _=>[]) 16 (unary ((items g a).foldl (advance F) r).val)) s₃=s₄:=by
    funext j
    by_cases hj:j.val<21
    · let i:Fin 21:=⟨j.val,hj⟩
      have he:callBank i=j:=Fin.ext rfl
      rw[←he,callBank_inj.extend_apply]
      by_cases hh:i=16
      · rw[hh];change _=s₄ 16;simp[s₄,b]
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
  have hcomb:=combine_exec o G v b s₄ (by simpa[s₄] using hv) (by simp[s₄])
  have hclean:update (update s₄ 16 []) 24 (unary (G v b).val)=
      update s 24 (unary (G v b).val):=by
    funext j
    by_cases hj:j=16
    · subst j;simpa[s₄,callBank] using (hp 16).symm
    · by_cases h24:j=24 <;> (try subst j) <;> simp_all[s₄]
  rw[hclean] at hcomb
  let s₅:=update s 24 (unary (G v b).val)
  have hpush:=Executes.seq (Executes.push (o:=o) (22:Fin 27) true s₅)
    (Executes.push (o:=o) (22:Fin 27) true _)
  have he:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq hcf (Executes.seq hcomb hpush))))
  have hfinal:update (update s₅ 22 (true::s₅ 22)) 22 (true::(true::s₅ 22))=
      update s₅ 22 (List.replicate (2*(a.val+1)) true):=by
    simp[s₅,hn,show 2*(a.val+1)=2*a.val+2 by omega,List.replicate_succ]
  simp only[update_self] at he
  rw[hfinal] at he
  refine ⟨_,?_,by simpa[rootBody,s₅,b] using he⟩
  have ha:a.val≤(g.encode [()]).length:=by
    have hn:g.query.vertices≤(g.encode [()]).length:=by
      simp only[Pins.encode,Input.encode,codeRows,tableCode,List.length_append,unary,
        List.length_replicate,List.length_cons,List.length_nil]
      omega
    omega
  have hpow:1+(g.encode [()]).length≤(1+(g.encode [()]).length)^3:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  have hh:1≤(1+(g.encode [()]).length)^3:=by
    calc 1=1^3:=by norm_num
         _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
  have hq:=b.isLt
  have hz:=v.isLt
  have hg:=(G v b).isLt
  have hqq:=Nat.mul_le_mul_left q hh
  have hzz:=Nat.mul_le_mul_left z hh
  dsimp[b] at hq hg
  nlinarith
end HomPhysicalFold
#print axioms HomPhysicalFold.rootBody_exec
