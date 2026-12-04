import HomPhysicalSweep
namespace HomPhysicalSweep
open HomHardness HomHardness.Blocks Function

def resetScan : Block (Fin 16) :=
  .seq (.copy 6 1 8) (.seq (.copy 7 9 8) scan)

def repeatedScan : Block (Fin 16) := .loop 11 .skip resetScan

def onePassCost (rs:List (Fin 2→Fin n)) : ℕ :=
  5*(rs.flatMap HomRelCode.rowCode).length+5*rs.length+scanCost rs+4

theorem resetScan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n))
    (x:Fin n→Bool) (s:Store (Fin 16))
    (hs:s 0=bits x) (hi:s 1=[]) (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[])
    (he:s 6=rs.flatMap HomRelCode.rowCode) (hm:s 7=List.replicate rs.length true)
    (ht:s 8=[]) (hc:s 9=[]) (hf:s 10=[]) :
    Executes o resetScan s (onePassCost rs)
      (update s 0 (bits (sweep rs x))) := by
  let a := update s 1 (rs.flatMap HomRelCode.rowCode)
  let b := update a 9 (List.replicate rs.length true)
  have h₁ : Executes o (.copy (6:Fin 16) 1 8) s
      (5*(rs.flatMap HomRelCode.rowCode).length+2) a := by
    simpa [he,hi,a] using copy_exec (o:=o) (6:Fin 16) 1 8
      (by decide) (by decide) (by decide) s ht
  have h₂' : Executes o (.copy (7:Fin 16) 9 8) a (5*rs.length+2) b := by
    simpa [a,b,hm,hc] using copy_exec (o:=o) (7:Fin 16) 9 8
      (by decide) (by decide) (by decide) a (by simp [a,ht])
  have h₃' := scan_exec o rs x [] b (by simp [b,a,hs]) (by simp [b,a])
    (by simp [b]) (by simp [b,a,h₂]) (by simp [b,a,h₃])
    (by simp [b,a,h₄]) (by simp [b,a,hf])
  have hout : update (update (update b 9 []) 1 []) 0 (bits (sweep rs x)) =
      update s 0 (bits (sweep rs x)) := by
    funext k
    by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h9:k=9 <;>
      (try subst k) <;> simp_all [b,a]
  rw [hout] at h₃'
  have hh := Executes.seq h₁ (Executes.seq h₂' h₃')
  convert hh using 1
  simp [onePassCost]
  omega

theorem repeatedScan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n))
    (k:ℕ) (x:Fin n→Bool) (s:Store (Fin 16))
    (hs:s 0=bits x) (hi:s 1=[]) (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[])
    (he:s 6=rs.flatMap HomRelCode.rowCode) (hm:s 7=List.replicate rs.length true)
    (ht:s 8=[]) (hc:s 9=[]) (hf:s 10=[])
    (hk:s 11=List.replicate k true) :
    Executes o repeatedScan s (k*(onePassCost rs+1)+1)
      (update (update s 11 []) 0 (bits ((sweep rs)^[k] x))) := by
  induction k generalizing x s with
  | zero =>
    have hout : update (update s 11 []) 0 (bits x)=s := by
      simp only [List.replicate_zero] at hk
      rw [←hs,←hk]
      simp
    simpa [repeatedScan,hout] using
      (Executes.done (o:=o) (a:=Block.skip) (b:=resetScan) hk)
  | succ k ih =>
    let a := update s 11 (List.replicate k true)
    let b := update a 0 (bits (sweep rs x))
    have hp := resetScan_exec o rs x a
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

theorem rowWords_length_le (rs:List (Fin 2→Fin n)) :
    (rs.flatMap HomRelCode.rowCode).length ≤ 2*n*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    simp only [List.flatMap_cons,List.length_append,List.length_cons,HomGraphRowScan.rowCode_pair,unary,List.length_replicate,List.length_nil] at *
    nlinarith

theorem onePassCost_le (rs:List (Fin 2→Fin n)) :
    onePassCost rs ≤ (28*n+29)*rs.length+5 := by
  have h := rowWords_length_le rs
  have h' := scanCost_le rs
  dsimp [onePassCost]
  nlinarith

theorem repeatedScan_cost_le (rs:List (Fin 2→Fin n)) (k:ℕ) :
    k*(onePassCost rs+1)+1 ≤ k*((28*n+29)*rs.length+6)+1 := by
  have h := onePassCost_le rs
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1

end HomPhysicalSweep
#print axioms HomPhysicalSweep.repeatedScan_exec
#print axioms HomPhysicalSweep.repeatedScan_cost_le
