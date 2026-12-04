import HomPruneForceWord

namespace HomPrunePinWord
open HomHardness HomHardness.Blocks HomRelCode Function

/-- HomPinDecoder's finite dispatch, allowing a fixed action rather than just a literal. -/
def select (acts:List (Block (Fin 16))) : Block (Fin 16) :=
  match acts with
  | []=>.skip
  | a::as=>.branch 0 .skip a (select as)

theorem select_exec (o:Word→Option ℕ) (acts:List (Block (Fin 16)))
    (i:Fin acts.length) (tail:Word) (s v:Store (Fin 16)) (n:ℕ)
    (hs:s 0=unary i.val++tail)
    (ha:Executes o acts[i] (update s 0 tail) n v) :
    Executes o (select acts) s (i.val+1+n) v := by
  induction acts generalizing s with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases i with
    | mk k hk =>
      cases k with
      | zero =>
        have hh:=Executes.zero (o:=o) (a:=Block.skip) (c:=select as)
          (show s 0=false::tail by simpa [unary] using hs) ha
        convert hh using 1
      | succ k =>
        let j:Fin as.length:=⟨k,by simpa using hk⟩
        let t:=update s 0 (unary k++tail)
        have h₁:Executes o as[j] (update t 0 tail) n v := by simpa [t,j] using ha
        have hr:=ih j t (by simp [t,j]) h₁
        have hh:=Executes.one (o:=o) (a:=Block.skip) (b:=a)
          (show s 0=true::(unary k++tail) by simpa [unary,List.replicate_succ] using hs) hr
        convert hh using 1
        dsimp [j]
        omega

def pin {h:ℕ} (act:Option (Fin h)→Block (Fin 16)) : Block (Fin 16) :=
  .branch 0 .skip (act none) (select (List.ofFn (fun v=>act (some v))))
def dispatchCost {h:ℕ} (p:Option (Fin h)) : ℕ :=
  match p with
  | none => 1
  | some v => v.val+2

theorem pin_exec (o:Word→Option ℕ) {h:ℕ} (act:Option (Fin h)→Block (Fin 16))
    (p:Option (Fin h)) (tail:Word) (s v:Store (Fin 16)) (n:ℕ)
    (hs:s 0=optCode p++tail) (ha:Executes o (act p) (update s 0 tail) n v) :
    Executes o (pin act) s (dispatchCost p+n) v := by
  cases p with
  | none =>
    simpa [pin,dispatchCost] using Executes.zero (o:=o) (a:=Block.skip)
      (c:=select (List.ofFn (fun v=>act (some v)))) (by simpa [optCode] using hs) ha
  | some x =>
    let i:Fin (List.ofFn (fun v=>act (some v))).length:=⟨x.val,by simp⟩
    let t:=update s 0 (unary x.val++tail)
    have hh:=select_exec o (List.ofFn (fun v=>act (some v))) i tail t v n
      (by simp [t,i]) (by simpa [t,i] using ha)
    have he:=Executes.one (o:=o) (a:=Block.skip) (b:=act none)
      (show s 0=true::(unary x.val++tail) by simpa [optCode,vertexCode] using hs) hh
    convert he using 1
    simp [dispatchCost,i]
    omega

def action (w:Word) (bad:Bool) : Block (Fin 16) :=
  .seq (.literal 2 w) (if bad then .push 15 true else .skip)
def actionResult (s:Store (Fin 16)) (w:Word) (bad:Bool) : Store (Fin 16) :=
  let t:=update s 2 (w++s 2)
  if bad then update t 15 (true::s 15) else t

theorem action_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (w:Word) (bad:Bool) :
    Executes o (action w bad) s (w.length+2) (actionResult s w bad) := by
  have h₁:=literal_exec (o:=o) s (2:Fin 16) w
  cases bad
  · have hh:=Executes.seq h₁ (Executes.skip _)
    convert hh using 1
  · have hh:=Executes.seq h₁ (Executes.push (o:=o) (15:Fin 16) true _)
    convert hh using 1

def rewrite {h:ℕ} (word:Bool→Option (Fin h)→Word) (bad:Bool→Option (Fin h)→Bool) :
    Block (Fin 16) :=
  .branch 6 .skip
    (pin (fun p=>action (word false p) (bad false p)))
    (pin (fun p=>action (word true p) (bad true p)))

theorem rewrite_exec (o:Word→Option ℕ) {h:ℕ}
    (word:Bool→Option (Fin h)→Word) (bad:Bool→Option (Fin h)→Bool)
    (b:Bool) (p:Option (Fin h)) (tail forces:Word) (s:Store (Fin 16))
    (hs:s 0=optCode p++tail) (hf:s 6=b::forces) :
    Executes o (rewrite word bad) s (dispatchCost p+(word b p).length+3)
      (actionResult (update (update s 6 forces) 0 tail) (word b p) (bad b p)) := by
  let t:=update s 6 forces
  have hh:=pin_exec o (fun p=>action (word b p) (bad b p)) p tail t _ _
    (by simp [t,hs]) (action_exec o (update t 0 tail) (word b p) (bad b p))
  cases b
  · have he:=Executes.zero (o:=o) (a:=Block.skip)
      (c:=pin (fun p=>action (word true p) (bad true p))) hf hh
    convert he using 1
    omega
  · have he:=Executes.one (o:=o) (a:=Block.skip)
      (b:=pin (fun p=>action (word false p) (bad false p))) hf hh
    convert he using 1
    omega

end HomPrunePinWord
