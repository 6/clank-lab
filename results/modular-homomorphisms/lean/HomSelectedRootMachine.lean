import HomSelectedRootLoop
import Mathlib.Data.List.FinRange
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity Function
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def selectedRoots (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z) (v:Fin z):Block (Fin 27):=
  .seq (.copy 21 26 23) (.seq (.token 26 25 23) (.seq (.erase 26)
    (.seq (.literal 24 (unary v.val)) (selectedLoop F r G))))
noncomputable def selectedMachine (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (v:Fin z):Machine:=(selectedRoots F r G v).machine 21 24
theorem selectedRoots_exec (o:Word→Option ℕ) (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (v:Fin z) (g:Pins simpleGraphSignature h):
    ∃time≤(210*q+50*h+3*z+104200)*(1+(g.encode [()]).length)^4,
      ∃t:Store (Fin 27),Executes o (selectedRoots F r G v)
        (update (fun _=>[]) 21 (g.encode [()])) time t ∧
        t 24=unary (((List.finRange g.query.vertices).foldl (selectedAdvance F r G g) v).val):=by
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let suffix:=unary rs.length++(rs.flatMap rowCode++(List.ofFn g.fixAt).flatMap optCode)
  have hencode:g.encode [()]=unary n++suffix:=by
    simp[Pins.encode,Input.encode,codeRows,tableCode,n,rs,suffix,List.append_assoc]
  let s:Store (Fin 27):=update (fun _=>[]) 21 (g.encode [()])
  let a:=update s 26 (g.encode [()])
  let b:=update (update a 26 suffix) 25 (List.replicate n true)
  let c:=update b 26 []
  let d:=update c 24 (unary v.val)
  have h₁:Executes o (.copy (21:Fin 27) 26 23) s (5*(g.encode [()]).length+2) a:=by
    simpa[s,a] using copy_exec (o:=o) (21:Fin 27) 26 23
      (by decide) (by decide) (by decide) s (by simp[s])
  have h₂:Executes o (.token (26:Fin 27) 25 23) a (4*n+5) b:=by
    simpa[b,a,s] using token_exec (o:=o) (26:Fin 27) 25 23
      (by decide) (by decide) (by decide) n suffix a (by simp[a,hencode]) (by simp[a,s])
  have h₃:Executes o (.erase (26:Fin 27)) b (2*suffix.length+1) c:=by
    exact erase_exec (o:=o) (26:Fin 27) suffix b (by simp[b])
  have h₄:Executes o (.literal (24:Fin 27) (unary v.val)) c (v.val+2) d:=by
    simpa[c,b,a,s,d,unary] using literal_exec (o:=o) c (24:Fin 27) (unary v.val)
  obtain ⟨rt,hrt,hr⟩:=selectedLoop_exec o F r G g (List.finRange n) 0
    (by
      rw [List.map_coe_finRange]
      apply List.ext_getElem
      · simp [n]
      · intro i hi hj
        simp) v d
    (by intro i
        have h21:callBank i≠21:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
        have h24:callBank i≠24:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
        have h25:callBank i≠25:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
        have h26:callBank i≠26:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
        simp[d,c,b,a,s,h21,h24,h25,h26])
    (by simp[d,c,b,a,s]) (by simp[d,c,b,a,s]) (by simp[d,c,b,a,s])
    (by simp[d]) (by simp[d,c,b,n])
  have he:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ hr)))
  refine ⟨_,?_,_,by simpa[selectedRoots,s] using he,by simp[n]⟩
  have hlen:(g.encode [()]).length=n+1+suffix.length:=by
    rw[hencode];simp[unary];omega
  have hL:n≤(g.encode [()]).length:=by omega
  have hs:suffix.length≤(g.encode [()]).length:=by omega
  have hpow:(1+(g.encode [()]).length)^3≤(1+(g.encode [()]).length)^4:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    calc _=1*(1+(g.encode [()]).length)^3:=by omega
         _≤(1+(g.encode [()]).length)*(1+(g.encode [()]).length)^3:=
           Nat.mul_le_mul_right _ hh
         _=(1+(g.encode [()]).length)^4:=by ring
  have hproduct:=Nat.mul_le_mul hL (show
    (210*q+50*h+2*z+104000)*(1+(g.encode [()]).length)^3+1≤
    (210*q+50*h+2*z+104001)*(1+(g.encode [()]).length)^3 from by
      have hh:1≤(1+(g.encode [()]).length)^3:=by
        calc 1=1^3:=by norm_num
             _≤(1+(g.encode [()]).length)^3:=Nat.pow_le_pow_left (by omega) 3
      nlinarith)
  have hv:=v.isLt
  have hp1:1+(g.encode [()]).length≤(1+(g.encode [()]).length)^4:=by
    have hh:1≤1+(g.encode [()]).length:=by omega
    nlinarith [sq_nonneg ((1+(g.encode [()]).length):ℤ)]
  have hp4:1≤(1+(g.encode [()]).length)^4:=by
    calc 1=1^4:=by norm_num
         _≤(1+(g.encode [()]).length)^4:=Nat.pow_le_pow_left (by omega) 4
  have hz:=Nat.mul_le_mul_left z hp4
  simp only[List.length_finRange] at hrt
  nlinarith
theorem selectedMachine_polynomial (o:Word→Option ℕ) (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (v:Fin z) (g:Pins simpleGraphSignature h):
    ∃fuel≤(210*q+50*h+3*z+104201)*(1+(g.encode [()]).length)^4,
      (selectedMachine F r G v).execute o fuel (g.encode [()]) =
        some (unary (((List.finRange g.query.vertices).foldl (selectedAdvance F r G g) v).val)):=by
  obtain ⟨time,ht,t,he,ho⟩:=selectedRoots_exec o F r G v g
  refine ⟨time+1,?_,?_⟩
  · have hp:1≤(1+(g.encode [()]).length)^4:=by
      calc 1=1^4:=by norm_num
           _≤(1+(g.encode [()]).length)^4:=Nat.pow_le_pow_left (by omega) 4
    nlinarith
  · simpa[selectedMachine,ho] using he.machine (inp:=21) (out:=24)
end HomPhysicalFold
#print axioms HomPhysicalFold.selectedRoots_exec

#print axioms HomPhysicalFold.selectedMachine_polynomial
