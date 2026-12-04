import HomFiniteFoldLoop
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace HomPhysicalRoot
open HomHardness HomHardness.Blocks Function HomRelCode

def flagWord (b:Bool):Word:=if b then [true] else []
def bitStep:Block (Fin 6):=
  .branch 4 .skip .skip (.seq (.erase 2) (.push 2 true))
def scan:Block (Fin 6):=.loop 1 .skip bitStep
def rootCheck:Block (Fin 6):=.seq (.copy 0 4 5) scan
def bitCost (old bit:Bool):ℕ:=if bit then 3+2*(flagWord old).length else 2
def scanCost:Bool→Word→ℕ
  | _,[]=>1
  | old,b::bs=>1+bitCost old b+scanCost (old||b) bs

theorem bit_exec (o:Word→Option ℕ) (old bit:Bool) (tail:Word) (s:Store (Fin 6))
    (hs:s 4=bit::tail) (hf:s 2=flagWord old) :
    Executes o bitStep s (bitCost old bit)
      (update (update s 4 tail) 2 (flagWord (old||bit))) := by
  cases bit with
  | false=>
    have hh:=Executes.zero (o:=o) (a:=Block.skip)
      (c:=Block.seq (.erase 2) (.push 2 true)) hs (Executes.skip _)
    have ht:update (update s 4 tail) 2 (flagWord (old||false))=update s 4 tail:=by
      simp[hf]
    rw[ht]
    simpa[bitStep,bitCost] using hh
  | true=>
    let a:=update s 4 tail
    let b:=update a 2 []
    have h₁:=erase_exec (o:=o) (2:Fin 6) (flagWord old) a (by simp[a,hf])
    have h₂:=Executes.push (o:=o) (2:Fin 6) true b
    have hh:=Executes.one (o:=o) (a:=Block.skip) (b:=Block.skip) hs
      (Executes.seq h₁ h₂)
    cases old <;> simpa[bitStep,bitCost,flagWord,a,b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem scan_exec (o:Word→Option ℕ) (old:Bool) (left tail:Word) (s:Store (Fin 6))
    (hs:s 4=left++tail) (hc:s 1=List.replicate left.length true)
    (hf:s 2=flagWord old) :
    Executes o scan s (scanCost old left)
      (update (update (update s 1 []) 4 tail) 2 (flagWord (old||left.contains true))) := by
  induction left generalizing old s with
  | nil=>
    have he:=Executes.done (o:=o) (a:=Block.skip) (b:=bitStep) hc
    have ht:update (update (update s 1 []) 4 tail) 2 (flagWord old)=s:=by
      funext j
      by_cases h1:j=1
      · subst j; simpa using hc.symm
      · by_cases h4:j=4
        · subst j; simpa using hs.symm
        · by_cases h2:j=2
          · subst j; simpa using hf.symm
          · simp[h1,h2,h4]
    simpa[scan,scanCost,ht] using he
  | cons bit left ih=>
    let a:=update s 1 (List.replicate left.length true)
    let b:=update (update a 4 (left++tail)) 2 (flagWord (old||bit))
    have h₁:=bit_exec o old bit (left++tail) a
      (by simpa[a] using hs) (by simp[a,hf])
    have h₂:=ih (old||bit) b (by simp[b]) (by simp[b,a]) (by simp[b])
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (show s 1=true::List.replicate left.length true by
        simpa[List.replicate_succ] using hc) h₁ h₂
    have ht:update (update (update b 1 []) 4 tail)
        2 (flagWord (old||bit||left.contains true))=
      update (update (update s 1 []) 4 tail)
        2 (flagWord (old||(bit::left).contains true)):=by
      funext j; fin_cases j <;> simp[b,a,Bool.or_assoc]
    rw[ht] at he
    simpa[scan,scanCost,Nat.add_assoc] using he

theorem scanCost_linear (old:Bool) (left:Word):scanCost old left≤6*left.length+1:=by
  induction left generalizing old with
  | nil=>simp[scanCost]
  | cons bit left ih=>
    have hi:=ih (old||bit)
    have hb:bitCost old bit≤5:=by cases old <;> cases bit <;> simp[bitCost,flagWord]
    simp only[scanCost,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem rootCheck_exec (o:Word→Option ℕ) (left tail:Word) (s:Store (Fin 6))
    (hs:s 0=left++tail) (hc:s 1=List.replicate left.length true)
    (hf:s 2=[]) (h4:s 4=[]) (h5:s 5=[]) :
    ∃time≤5*(left++tail).length+6*left.length+3,
      Executes o rootCheck s time
        (update (update (update s 1 []) 4 tail) 2 (flagWord (left.contains true))) := by
  let a:=update s 4 (left++tail)
  have h₁:Executes o (.copy (0:Fin 6) 4 5) s (5*(left++tail).length+2) a:=by
    simpa[a,hs,h4] using copy_exec (o:=o) (0:Fin 6) 4 5 (by decide) (by decide) (by decide) s h5
  have h₂:=scan_exec o false left tail a (by simp[a]) (by simp[a,hc])
    (by simp[a,hf,flagWord])
  have he:=Executes.seq h₁ h₂
  have ht:update (update (update a 1 []) 4 tail) 2 (flagWord (false||left.contains true))=
      update (update (update s 1 []) 4 tail) 2 (flagWord (left.contains true)):=by
    funext j; fin_cases j <;> simp[a]
  rw[ht] at he
  refine ⟨5*(left++tail).length+2+scanCost false left,?_,?_⟩
  · have hh:=scanCost_linear false left
    omega
  · simpa[rootCheck,a,hs,h4] using he
end HomPhysicalRoot
#print axioms HomPhysicalRoot.rootCheck_exec
