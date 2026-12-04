import HomSweepReach
namespace HomPhysicalSweep
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomExplicitSAT Function

def falseFill : Block (Fin 16) := .loop 2 (.push 0 false) (.push 0 false)

theorem falseFill_exec (o:Word→Option ℕ) (k:ℕ) (s:Store (Fin 16))
    (hc:s 2=List.replicate k true) :
    Executes o falseFill s (2*k+1)
      (update (update s 2 []) 0 (List.replicate k false++s 0)) := by
  induction k generalizing s with
  | zero =>
    have hout : update (update s 2 []) 0 (s 0)=s := by
      simp only [List.replicate_zero] at hc
      rw [←hc]; simp
    simpa [falseFill,hout] using
      (Executes.done (o:=o) (a:=Block.push 0 false) (b:=Block.push 0 false) hc)
  | succ k ih =>
    let a := update s 2 (List.replicate k true)
    let b := update a 0 (false::s 0)
    have hp : Executes o (.push (0:Fin 16) false) a 1 b := by
      simpa [b,a] using Executes.push (o:=o) (0:Fin 16) false a
    have hr := ih b (by simp [b,a])
    have hh := Executes.loopOne (o:=o) (a:=Block.push 0 false)
      (by simpa [List.replicate_succ] using hc) hp hr
    have hout : update (update b 2 []) 0 (List.replicate k false++b 0)=
        update (update s 2 []) 0 (List.replicate (k+1) false++s 0) := by
      funext j
      by_cases h0:j=0 <;> by_cases h2:j=2 <;> (try subst j) <;>
        simp_all [b,a,List.replicate_succ',List.append_assoc]
    rw [hout] at hh
    convert hh using 1
    omega

def zeroBits (n:ℕ) : Word :=
  if n=0 then [] else true::List.replicate (n-1) false

theorem zeroBits_eq (n:ℕ) :
    zeroBits n=bits (fun v:Fin n=>decide (v.val=0)) := by
  cases n with
  | zero => simp [zeroBits,bits]
  | succ k =>
    simp [zeroBits,bits,List.ofFn_succ]

def rootInit : Block (Fin 16) :=
  .seq (.copy 11 2 8)
    (.seq falseFill (.branch 0 .skip (.push 0 true) (.push 0 true)))

def rootInitCost (n:ℕ) : ℕ := 7*n+5

theorem rootInit_exec (o:Word→Option ℕ) (n:ℕ) (s:Store (Fin 16))
    (hn:s 11=List.replicate n true) (h0:s 0=[]) (h2:s 2=[]) (h8:s 8=[]) :
    Executes o rootInit s (rootInitCost n) (update s 0 (zeroBits n)) := by
  let a := update s 2 (List.replicate n true)
  let b := update (update a 2 []) 0 (List.replicate n false)
  have h₁ : Executes o (.copy (11:Fin 16) 2 8) s (5*n+2) a := by
    simpa [hn,h2,a] using copy_exec (o:=o) (11:Fin 16) 2 8
      (by decide) (by decide) (by decide) s h8
  have h₂ : Executes o falseFill a (2*n+1) b := by
    simpa [a,b,h0] using falseFill_exec o n a (by simp [a])
  have h₃ : Executes o (.branch (0:Fin 16) .skip (.push 0 true) (.push 0 true))
      b 2 (update s 0 (zeroBits n)) := by
    cases n with
    | zero =>
      have hb:b= s := by
        funext j
        by_cases hj0:j=0 <;> by_cases hj2:j=2 <;> (try subst j) <;> simp_all [b,a]
      simp only [hb,zeroBits,ite_true]
      have hout:update s 0 []=s := by rw [←h0]; simp
      rw [hout]
      exact Executes.empty h0 (Executes.skip s)
    | succ k =>
      have hb : b 0=false::List.replicate k false := by simp [b,List.replicate_succ]
      have hp := Executes.push (o:=o) (0:Fin 16) true (update b 0 (List.replicate k false))
      have hh := Executes.zero (o:=o) (a:=Block.skip) (c:=Block.push 0 true) hb hp
      have hout : update (update b 0 (List.replicate k false)) 0
          (true::(update b 0 (List.replicate k false)) 0)=update s 0 (zeroBits (k+1)) := by
        funext j
        by_cases h0:j=0 <;> by_cases h2:j=2 <;> (try subst j) <;>
          simp_all [b,a,zeroBits]
      rw [hout] at hh
      simpa using hh
  have hh := Executes.seq h₁ (Executes.seq h₂ h₃)
  convert hh using 1
  dsimp [rootInitCost]
  omega

def resetTailScan : Block (Fin 16) :=
  .seq (.copy 6 1 8) (.seq (.copy 7 9 8) (.seq scan (.erase 1)))

def tailPassCost (rs:List (Fin 2→Fin n)) (tail:Word) : ℕ :=
  5*(rs.flatMap rowCode++tail).length+5*rs.length+scanCost rs+2*tail.length+5

theorem resetTailScan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n))
    (tail:Word) (x:Fin n→Bool) (s:Store (Fin 16))
    (hs:s 0=bits x) (hi:s 1=[]) (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[])
    (he:s 6=rs.flatMap rowCode++tail) (hm:s 7=List.replicate rs.length true)
    (ht:s 8=[]) (hc:s 9=[]) (hf:s 10=[]) :
    Executes o resetTailScan s (tailPassCost rs tail)
      (update s 0 (bits (sweep rs x))) := by
  let a := update s 1 (rs.flatMap rowCode++tail)
  let b := update a 9 (List.replicate rs.length true)
  let c := update (update (update b 9 []) 1 tail) 0 (bits (sweep rs x))
  have h₁ : Executes o (.copy (6:Fin 16) 1 8) s
      (5*(rs.flatMap rowCode++tail).length+2) a := by
    simpa [he,hi,a] using copy_exec (o:=o) (6:Fin 16) 1 8
      (by decide) (by decide) (by decide) s ht
  have h₂' : Executes o (.copy (7:Fin 16) 9 8) a (5*rs.length+2) b := by
    simpa [a,b,hm,hc] using copy_exec (o:=o) (7:Fin 16) 9 8
      (by decide) (by decide) (by decide) a (by simp [a,ht])
  have h₃' := scan_exec o rs x tail b (by simp [b,a,hs]) (by simp [b,a])
    (by simp [b]) (by simp [b,a,h₂]) (by simp [b,a,h₃])
    (by simp [b,a,h₄]) (by simp [b,a,hf])
  have h₄' := erase_exec (o:=o) (1:Fin 16) tail c (by simp [c])
  have hout : update c 1 []=update s 0 (bits (sweep rs x)) := by
    funext k
    by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h9:k=9 <;>
      (try subst k) <;> simp_all [c,b,a]
  rw [hout] at h₄'
  have hh := Executes.seq h₁ (Executes.seq h₂' (Executes.seq h₃' h₄'))
  convert hh using 1
  dsimp [tailPassCost]
  omega

def repeatedTailScan : Block (Fin 16) := .loop 11 .skip resetTailScan

theorem repeatedTailScan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n))
    (tail:Word) (k:ℕ) (x:Fin n→Bool) (s:Store (Fin 16))
    (hs:s 0=bits x) (hi:s 1=[]) (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[])
    (he:s 6=rs.flatMap rowCode++tail) (hm:s 7=List.replicate rs.length true)
    (ht:s 8=[]) (hc:s 9=[]) (hf:s 10=[])
    (hk:s 11=List.replicate k true) :
    Executes o repeatedTailScan s (k*(tailPassCost rs tail+1)+1)
      (update (update s 11 []) 0 (bits ((sweep rs)^[k] x))) := by
  induction k generalizing x s with
  | zero =>
    have hout : update (update s 11 []) 0 (bits x)=s := by
      simp only [List.replicate_zero] at hk
      rw [←hs,←hk]
      simp
    simpa [repeatedTailScan,hout] using
      (Executes.done (o:=o) (a:=Block.skip) (b:=resetTailScan) hk)
  | succ k ih =>
    let a := update s 11 (List.replicate k true)
    let b := update a 0 (bits (sweep rs x))
    have hp := resetTailScan_exec o rs tail x a
      (by simp [a,hs]) (by simp [a,hi]) (by simp [a,h₂])
      (by simp [a,h₃]) (by simp [a,h₄]) (by simp [a,he])
      (by simp [a,hm]) (by simp [a,ht]) (by simp [a,hc]) (by simp [a,hf])
    have hrec := ih (sweep rs x) b (by simp [b]) (by simp [b,a,hi])
      (by simp [b,a,h₂]) (by simp [b,a,h₃]) (by simp [b,a,h₄])
      (by simp [b,a,he]) (by simp [b,a,hm]) (by simp [b,a,ht])
      (by simp [b,a,hc]) (by simp [b,a,hf]) (by simp [b,a])
    have hh := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.replicate_succ] using hk) hp hrec
    have hout : update (update b 11 []) 0 (bits ((sweep rs)^[k] (sweep rs x))) =
        update (update s 11 []) 0 (bits ((sweep rs)^[k+1] x)) := by
      funext j
      by_cases h0:j=0 <;> by_cases h11:j=11 <;>
        (try subst j) <;> simp_all [b,a,Function.iterate_succ_apply]
    rw [hout] at hh
    convert hh using 1
    simp [Nat.add_mul]; omega

end HomPhysicalSweep
#print axioms HomPhysicalSweep.rootInit_exec
#print axioms HomPhysicalSweep.repeatedTailScan_exec
