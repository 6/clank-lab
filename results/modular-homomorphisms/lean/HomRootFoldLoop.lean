import HomRootFoldBody
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomPhysicalParity Function
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def rootLoop (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z):Block (Fin 27):=
  .loop 25 .skip (rootBody F r G)
def rootAdvance (F:Transition q h) (r:Fin q) (G:Fin z→Fin q→Fin z)
    (g:Pins simpleGraphSignature h) (v:Fin z) (a:Fin g.query.vertices):Fin z:=
  G v ((items g a).foldl (advance F) r)
theorem rootLoop_exec (o:Word→Option ℕ) (F:Transition q h) (r:Fin q)
    (G:Fin z→Fin q→Fin z) (g:Pins simpleGraphSignature h)
    (xs:List (Fin g.query.vertices)) (j:ℕ)
    (hseq:xs.map Fin.val=List.range' j xs.length) (v:Fin z) (s:Store (Fin 27))
    (hp:∀i:Fin 21,s (callBank i)=[])
    (hi:s 21=g.encode [()]) (hn:s 22=List.replicate (2*j) true)
    (ht:s 23=[]) (hv:s 24=unary v.val) (hc:s 25=List.replicate xs.length true):
    ∃time≤xs.length*((210*q+50*h+2*z+52000)*(1+(g.encode [()]).length)^3+1)+1,
      Executes o (rootLoop F r G) s time
        (update (update (update s 25 [])
          24 (unary (xs.foldl (rootAdvance F r G g) v).val))
          22 (List.replicate (2*(j+xs.length)) true)):=by
  induction xs generalizing j v s with
  | nil=>
    have hh:update (update (update s 25 []) 24 (unary v.val)) 22
        (List.replicate (2*(j+0)) true)=s:=by
      funext i
      by_cases h25:i=25 <;> by_cases h24:i=24 <;> by_cases h22:i=22 <;>
        (try subst i) <;> simp_all
    refine ⟨1,by simp,?_⟩
    simp only[Nat.add_zero] at hh
    simp only[List.foldl_nil,List.length_nil,Nat.add_zero]
    rw[hh]
    exact Executes.done (o:=o) (a:=Block.skip) (b:=rootBody F r G) (by simpa using hc)
  | cons a xs ih=>
    have hs:a.val=j ∧ xs.map Fin.val=List.range' (j+1) xs.length:=by
      simpa[List.range'_succ] using hseq
    let u:=update s 25 (List.replicate xs.length true)
    obtain ⟨bt,hbt,hb⟩:=rootBody_exec o F r G g a v u
      (by intro i;have he:callBank i≠25:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
          simpa[u,he] using hp i)
      (by simpa[u] using hi) (by simpa[u,hs.1] using hn)
      (by simpa[u] using ht) (by simpa[u] using hv)
    let v':=rootAdvance F r G g v a
    let w:=update (update u 24 (unary v'.val)) 22 (List.replicate (2*(a.val+1)) true)
    obtain ⟨rt,hrt,hr⟩:=ih (j+1) hs.2 v' w
      (by intro i
          have h22:callBank i≠22:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
          have h24:callBank i≠24:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
          have h25:callBank i≠25:=by intro hx;have hh:=congrArg (fun x:Fin 27=>x.val) hx;have hn:=i.isLt;dsimp[callBank] at hh;omega
          simpa[w,u,h22,h24,h25] using hp i)
      (by simpa[w,u] using hi) (by simp[w,hs.1])
      (by simpa[w,u] using ht) (by simp[w]) (by simp[w,u])
    have hbody:Executes o (rootBody F r G) u bt w:=by simpa[w,v',rootAdvance] using hb
    have he:=Executes.loopOne (o:=o)
      (show s 25=true::List.replicate xs.length true by simpa[List.replicate_succ] using hc)
      hbody hr
    have hout:update (update (update w 25 [])
        24 (unary (xs.foldl (rootAdvance F r G g) v').val))
        22 (List.replicate (2*(j+1+xs.length)) true)=
      update (update (update s 25 [])
        24 (unary ((a::xs).foldl (rootAdvance F r G g) v).val))
        22 (List.replicate (2*(j+(a::xs).length)) true):=by
      funext i
      fin_cases i <;> simp[w,u,v',List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    rw[hout] at he
    refine ⟨1+bt+rt,?_,by simpa[rootLoop,u,Nat.add_assoc] using he⟩
    simp only[List.length_cons,Nat.add_mul,Nat.one_mul]
    nlinarith
end HomPhysicalFold
#print axioms HomPhysicalFold.rootLoop_exec
