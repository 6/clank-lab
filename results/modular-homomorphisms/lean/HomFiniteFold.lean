import HomPinDecoder
import HomParityControls
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks Function HomRelCode

def choose {T:Type} (src:T) : List (Block T) → Block T
  | []=>.skip
  | c::cs=>.branch src .skip c (choose src cs)

theorem choose_exec {T:Type} [DecidableEq T] (o:Word→Option ℕ)
    (src:T) (cs:List (Block T)) (i:Fin cs.length) (tail:Word)
    (s t:Store T) (time:ℕ) (hs:s src=unary i.val++tail)
    (he:Executes o cs[i] (update s src tail) time t) :
    Executes o (choose src cs) s (i.val+1+time) t := by
  induction cs generalizing s with
  | nil=>exact Fin.elim0 i
  | cons c cs ih=>
    cases i using Fin.cases with
    | zero=>
      have hh:=Executes.zero (o:=o) (a:=Block.skip) (c:=choose src cs)
        (show s src=false::tail by simpa [unary] using hs) he
      simpa [choose] using hh
    | succ i=>
      let u:=update s src (unary i.val++tail)
      have hu:u src=unary i.val++tail:=by simp[u]
      have hh:=ih i u hu (by simpa[u] using he)
      have hn:s src=true::(unary i.val++tail):=by
        simpa[unary,List.replicate_succ,List.cons_append] using hs
      simpa[choose,u,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        Executes.one (o:=o) (a:=Block.skip) (b:=c) hn hh

variable {q h:ℕ}
abbrev Transition (q h:ℕ) := Bool→Bool→Option (Fin h)→Fin q→Fin q

def pin (F:Transition q h) (a b:Bool) (r:Fin q) : Block (Fin 4) :=
  .branch 1 .skip (.literal 2 (unary (F a b none r).val))
    (choose 1 (List.ofFn (fun v:Fin h=>Block.literal 2 (unary (F a b (some v) r).val))))

def parity (F:Transition q h) (r:Fin q) : Block (Fin 4) :=
  .branch 0 .skip
    (.branch 0 .skip (pin F false false r) (pin F false true r))
    (.branch 0 .skip (pin F true false r) (pin F true true r))

def step (F:Transition q h) : Block (Fin 4) :=
  choose 2 (List.ofFn (parity F))

def extra : Option (Fin h)→ℕ
  | none=>6
  | some v=>v.val+7

def stepCost (F:Transition q h) (a b:Bool) (p:Option (Fin h)) (r:Fin q) :=
  r.val+(F a b p r).val+extra p

theorem pin_exec (o:Word→Option ℕ) (F:Transition q h)
    (a b:Bool) (p:Option (Fin h)) (r:Fin q) (tail:Word) (s:Store (Fin 4))
    (hs:s 1=optCode p++tail) (hr:s 2=[]) :
    Executes o (pin F a b r) s ((F a b p r).val+extra p-3)
      (update (update s 1 tail) 2 (unary (F a b p r).val)) := by
  cases p with
  | none=>
    have hh:=Executes.zero (o:=o) (a:=Block.skip)
      (c:=choose 1 (List.ofFn (fun v:Fin h=>Block.literal 2 (unary (F a b (some v) r).val))))
      (show s 1=false::tail by simpa[optCode] using hs)
      (literal_exec (o:=o) (update s 1 tail) (2:Fin 4) (unary (F a b none r).val))
    convert hh using 1 <;> simp[pin,extra,unary,hr]
    omega
  | some v=>
    let cs:=List.ofFn (fun v:Fin h=>Block.literal (2:Fin 4) (unary (F a b (some v) r).val))
    let i:Fin cs.length:=⟨v.val,by simp[cs]⟩
    let u:=update s 1 (unary v.val++tail)
    have he:Executes o cs[i] (update u 1 tail) ((F a b (some v) r).val+2)
        (update (update s 1 tail) 2 (unary (F a b (some v) r).val)):=by
      simpa[cs,i,u,unary,hr] using
        literal_exec (o:=o) (update u 1 tail) (2:Fin 4) (unary (F a b (some v) r).val)
    have hc:=choose_exec o (1:Fin 4) cs i tail u _ _ (by simp[u,i]) he
    have hh:=Executes.one (o:=o) (a:=Block.skip)
      (b:=Block.literal 2 (unary (F a b none r).val))
      (show s 1=true::(unary v.val++tail) by simpa[optCode,vertexCode] using hs) hc
    convert hh using 1
    simp[pin,cs]
    dsimp[extra,i]
    omega

theorem parity_exec (o:Word→Option ℕ) (F:Transition q h)
    (a b:Bool) (p:Option (Fin h)) (r:Fin q) (ptail tail:Word) (s:Store (Fin 4))
    (hp:s 0=a::b::ptail) (hs:s 1=optCode p++tail) (hr:s 2=[]) :
    Executes o (parity F r) s ((F a b p r).val+extra p-1)
      (update (update (update s 0 ptail) 1 tail) 2 (unary (F a b p r).val)) := by
  let u:=update s 0 (b::ptail)
  let v:=update u 0 ptail
  have hh:=pin_exec o F a b p r tail v (by simp[v,u,hs]) (by simp[v,u,hr])
  have hk:Executes o
      (.branch (0:Fin 4) .skip (pin F a false r) (pin F a true r)) u
      (1+((F a b p r).val+extra p-3))
      (update (update (update s 0 ptail) 1 tail) 2 (unary (F a b p r).val)):=by
    cases b with
    | false=>exact Executes.zero (w:=ptail) (by simp[u]) (by simpa[v,u] using hh)
    | true=>exact Executes.one (w:=ptail) (by simp[u]) (by simpa[v,u] using hh)
  have he:Executes o (parity F r) s
      (1+(1+((F a b p r).val+extra p-3)))
      (update (update (update s 0 ptail) 1 tail) 2 (unary (F a b p r).val)):=by
    cases a with
    | false=>exact Executes.zero hp hk
    | true=>exact Executes.one hp hk
  convert he using 1
  cases p <;> simp[extra] <;> omega

theorem step_exec (o:Word→Option ℕ) (F:Transition q h)
    (a b:Bool) (p:Option (Fin h)) (r:Fin q) (ptail tail:Word) (s:Store (Fin 4))
    (hp:s 0=a::b::ptail) (hs:s 1=optCode p++tail) (hr:s 2=unary r.val) :
    Executes o (step F) s (stepCost F a b p r)
      (update (update (update s 0 ptail) 1 tail) 2 (unary (F a b p r).val)) := by
  let cs:=List.ofFn (parity F)
  let i:Fin cs.length:=⟨r.val,by simp[cs]⟩
  let u:=update s 2 []
  have he:=parity_exec o F a b p r ptail tail u (by simp[u,hp]) (by simp[u,hs]) (by simp[u])
  have hh:=choose_exec o (2:Fin 4) cs i [] s _ _ (by simpa[i] using hr)
    (by simpa[cs,i,u] using he)
  have hout:update (update (update u 0 ptail) 1 tail) 2 (unary (F a b p r).val)=
      update (update (update s 0 ptail) 1 tail) 2 (unary (F a b p r).val):=by
    funext j; fin_cases j <;> simp[u]
  rw[hout] at hh
  convert hh using 1
  simp[step,cs]
  dsimp[stepCost,i]
  cases p <;> simp[extra] <;> omega

theorem stepCost_bound (F:Transition q h) (a b:Bool) (p:Option (Fin h)) (r:Fin q) :
    stepCost F a b p r≤2*q+h+7 := by
  have hr:=r.isLt
  have hf:=(F a b p r).isLt
  cases p with
  | none=>simp[stepCost,extra]; omega
  | some v=>have hv:=v.isLt; simp[stepCost,extra]; omega
end HomPhysicalFold
#print axioms HomPhysicalFold.step_exec
