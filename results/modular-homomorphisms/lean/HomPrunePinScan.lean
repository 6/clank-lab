import HomPrunePinWord

namespace HomPrunePinWord
open HomHardness HomHardness.Blocks HomRelCode Function

def scan {h:ℕ} (word:Bool→Option (Fin h)→Word) (bad:Bool→Option (Fin h)→Bool) :
    Block (Fin 16) := .loop 1 .skip (rewrite word bad)
def scanCost {h:ℕ} (word:Bool→Option (Fin h)→Word)
    (es:List (Bool×Option (Fin h))) : ℕ :=
  (es.map (fun e=>dispatchCost e.2+(word e.1 e.2).length+4)).sum+1
def flags {h:ℕ} (bad:Bool→Option (Fin h)→Bool) (es:List (Bool×Option (Fin h))) : Word :=
  es.reverse.flatMap (fun e=>if bad e.1 e.2 then [true] else [])
def scanResult {h:ℕ} (s:Store (Fin 16)) (word:Bool→Option (Fin h)→Word)
    (bad:Bool→Option (Fin h)→Bool) (es:List (Bool×Option (Fin h)))
    (tail forces:Word) : Store (Fin 16) :=
  update (update (update (update (update s 1 []) 0 tail) 6 forces)
    2 (es.reverse.flatMap (fun e=>word e.1 e.2)++s 2)) 15 (flags bad es++s 15)

theorem scan_exec (o:Word→Option ℕ) {h:ℕ}
    (word:Bool→Option (Fin h)→Word) (bad:Bool→Option (Fin h)→Bool)
    (es:List (Bool×Option (Fin h))) (tail forces:Word) (s:Store (Fin 16))
    (hs:s 0=es.flatMap (fun e=>optCode e.2)++tail)
    (hf:s 6=es.map Prod.fst++forces) (hc:s 1=List.replicate es.length true) :
    Executes o (scan word bad) s (scanCost word es) (scanResult s word bad es tail forces) := by
  induction es generalizing s with
  | nil =>
    have hh:=Executes.done (o:=o) (a:=Block.skip) (b:=rewrite word bad) hc
    have hout:scanResult s word bad [] tail forces=s := by
      simp only [List.flatMap_nil,List.nil_append] at hs
      simp only [List.map_nil,List.nil_append] at hf
      simp only [List.length_nil,List.replicate_zero] at hc
      funext k
      by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h2:k=2 <;>
        by_cases h6:k=6 <;> by_cases h15:k=15 <;> (try subst k) <;>
        simp_all [scanResult,flags]
    simpa [scan,scanCost,hout] using hh
  | cons e es ih =>
    let a:=update s 1 (List.replicate es.length true)
    let b:=actionResult (update (update a 6 (es.map Prod.fst++forces))
      0 (es.flatMap (fun e=>optCode e.2)++tail)) (word e.1 e.2) (bad e.1 e.2)
    have h₁:Executes o (rewrite word bad) a
        (dispatchCost e.2+(word e.1 e.2).length+3) b :=
      rewrite_exec o word bad e.1 e.2 _ _ a
        (by simpa [a,List.append_assoc] using hs) (by simpa [a] using hf)
    have hb0:b 0=es.flatMap (fun e=>optCode e.2)++tail := by
      simp [b,actionResult]; split <;> simp_all
    have hb6:b 6=es.map Prod.fst++forces := by
      simp [b,actionResult]; split <;> simp_all
    have hb1:b 1=List.replicate es.length true := by
      simp [b,actionResult]; split <;> simp_all [a]
    have h₂:=ih b hb0 hb6 hb1
    have he:=Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂
    have hout:scanResult b word bad es tail forces=
        scanResult s word bad (e::es) tail forces := by
      funext k
      by_cases hbad:bad e.1 e.2 <;> fin_cases k <;>
        simp [hbad,scanResult,flags,b,actionResult,a,List.flatMap_append,List.append_assoc]
    rw [hout] at he
    convert he using 1
    simp [scanCost]
    omega

theorem scanCost_le {h:ℕ} (word:Bool→Option (Fin h)→Word)
    (es:List (Bool×Option (Fin h))) (L:ℕ)
    (hl:∀ b p,(word b p).length≤L) :
    scanCost word es≤(h+L+6)*es.length+1 := by
  induction es with
  | nil => simp [scanCost]
  | cons e es ih =>
    have h₁:=hl e.1 e.2
    have h₂:dispatchCost e.2≤h+2 := by
      cases hp:e.2 with
      | none => simp [dispatchCost]
      | some v => dsimp [dispatchCost]; omega
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

/-- Concrete fixed-host pruning table; all colours are literal finite-control cases. -/
def newPin {h k:ℕ} (drop:Fin h→Bool) (recode:Fin h→Fin k) (parent:Fin k)
    (forced:Bool) : Option (Fin h)→Option (Fin k)
  | none=>if forced then some parent else none
  | some v=>if drop v||forced then some parent else some (recode v)
def badPin {h:ℕ} (drop:Fin h→Bool) (parent:Fin h)
    (forced:Bool) : Option (Fin h)→Bool
  | none=>false
  | some v=>forced && !drop v && decide (v≠parent)

theorem badPin_true {h:ℕ} (drop:Fin h→Bool) (parent:Fin h)
    (forced:Bool) (p:Option (Fin h)) :
    badPin drop parent forced p=true ↔
      forced=true ∧ ∃ v,p=some v ∧ drop v=false ∧ v≠parent := by
  cases p <;> simp [badPin,Bool.and_eq_true,and_assoc]

end HomPrunePinWord
