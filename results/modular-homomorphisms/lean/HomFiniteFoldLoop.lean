import HomFiniteFold
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace HomPhysicalFold
open HomHardness HomHardness.Blocks Function HomRelCode

abbrev Item (h:ℕ):=(Bool×Bool)×Option (Fin h)
def parityWord (xs:List (Item h)):Word:=xs.flatMap (fun x=>[x.1.1,x.1.2])
def pinWord (xs:List (Item h)):Word:=xs.flatMap (fun x=>optCode x.2)
def run (F:Transition q h):Block (Fin 4):=.loop 3 .skip (step F)
def advance (F:Transition q h) (r:Fin q) (x:Item h):Fin q:=F x.1.1 x.1.2 x.2 r
def runCost (F:Transition q h):Fin q→List (Item h)→ℕ
  | _,[]=>1
  | r,x::xs=>1+stepCost F x.1.1 x.1.2 x.2 r+runCost F (advance F r x) xs

theorem run_exec (o:Word→Option ℕ) (F:Transition q h)
    (xs:List (Item h)) (r:Fin q) (ptail tail:Word) (s:Store (Fin 4))
    (hp:s 0=parityWord xs++ptail) (hs:s 1=pinWord xs++tail)
    (hr:s 2=unary r.val) (hn:s 3=List.replicate xs.length true) :
    Executes o (run F) s (runCost F r xs)
      (update (update (update (update s 3 []) 0 ptail) 1 tail)
        2 (unary (xs.foldl (advance F) r).val)) := by
  induction xs generalizing r s with
  | nil=>
    have he:=Executes.done (o:=o) (a:=Block.skip) (b:=step F) hn
    have ht:update (update (update (update s 3 []) 0 ptail) 1 tail) 2 (unary r.val)=s:=by
      funext j; fin_cases j <;> simp_all[parityWord,pinWord]
    simpa[run,runCost,ht] using he
  | cons x xs ih=>
    let a:=update s 3 (List.replicate xs.length true)
    let b:=update (update (update a 0 (parityWord xs++ptail)) 1 (pinWord xs++tail))
      2 (unary (advance F r x).val)
    have h₁:=step_exec o F x.1.1 x.1.2 x.2 r
      (parityWord xs++ptail) (pinWord xs++tail) a
      (by simpa[a,parityWord,List.append_assoc] using hp)
      (by simpa[a,pinWord,List.append_assoc] using hs)
      (by simp[a,hr])
    have h₂:=ih (advance F r x) b (by simp[b]) (by simp[b]) (by simp[b])
      (by simp[b,a])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (show s 3=true::List.replicate xs.length true by
        simpa[List.replicate_succ] using hn) h₁ h₂
    have ht:update (update (update (update b 3 []) 0 ptail) 1 tail)
        2 (unary (xs.foldl (advance F) (advance F r x)).val)=
      update (update (update (update s 3 []) 0 ptail) 1 tail)
        2 (unary ((x::xs).foldl (advance F) r).val):=by
      funext j; fin_cases j <;> simp[b,a]
    rw[ht] at he
    simpa[run,runCost,Nat.add_assoc] using he

theorem runCost_linear (F:Transition q h) (r:Fin q) (xs:List (Item h)) :
    runCost F r xs≤xs.length*(2*q+h+8)+1:=by
  induction xs generalizing r with
  | nil=>simp[runCost]
  | cons x xs ih=>
    have ha:=stepCost_bound F x.1.1 x.1.2 x.2 r
    have hb:=ih (advance F r x)
    simp only[runCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The host/modulus-dependent function is compiled into finite control.
The loop itself charges every physical read and write. -/
theorem run_polynomial (o:Word→Option ℕ) (F:Transition q h)
    (xs:List (Item h)) (r:Fin q) (ptail tail:Word) (s:Store (Fin 4))
    (hp:s 0=parityWord xs++ptail) (hs:s 1=pinWord xs++tail)
    (hr:s 2=unary r.val) (hn:s 3=List.replicate xs.length true) :
    ∃time≤xs.length*(2*q+h+8)+1, Executes o (run F) s time
      (update (update (update (update s 3 []) 0 ptail) 1 tail)
        2 (unary (xs.foldl (advance F) r).val)) :=
  ⟨runCost F r xs,runCost_linear F r xs,run_exec o F xs r ptail tail s hp hs hr hn⟩
end HomPhysicalFold
#print axioms HomPhysicalFold.run_polynomial
