import HomGraphRowScan

namespace HomPinDecoder
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function

/-- A fixed finite list is compiled into control; no oracle or semantic table access. -/
def select (ws:List Word) : Block (Fin 5) :=
  match ws with
  | []=>.skip
  | w::ws=>.branch 0 .skip (.literal 2 w) (select ws)

theorem select_exec (o:Word→Option ℕ) (ws:List Word) (i:Fin ws.length)
    (tail:Word) (s:Store (Fin 5)) (hs:s 0=unary i.val++tail) :
    Executes o (select ws) s (i.val+(ws[i]).length+2)
      (update (update s 0 tail) 2 (ws[i]++s 2)) := by
  induction ws generalizing s with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    cases i with
    | mk k hk =>
      cases k with
      | zero =>
        have hsrc : s 0=false::tail := by simpa [unary] using hs
        have he := literal_exec (o:=o) (update s 0 tail) (2:Fin 5) w
        have hh := Executes.zero (o:=o) (a:=Block.skip) (c:=select ws) hsrc he
        convert hh using 1; simp [select]
        omega
      | succ k =>
        let j : Fin ws.length := ⟨k,by simpa using hk⟩
        let t := update s 0 (unary k++tail)
        have hr := ih j t (by simp [t,j])
        have hsrc : s 0=true::(unary k++tail) := by
          simpa [unary,List.replicate_succ] using hs
        have hh := Executes.one (o:=o) (a:=Block.skip) (b:=Block.literal 2 w) hsrc hr
        have hout : update (update t 0 tail) 2 (ws[j]++t 2)=
            update (update s 0 tail) 2 (ws[j]++s 2) := by
          simp [t]
        rw [hout] at hh
        convert hh using 1; simp [select,j]
        omega


def pin {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Block (Fin 5) :=
  .branch 0 .skip (.literal 2 noneWord) (select (List.ofFn emit))

def mask {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Option (Fin h)→Word
  | none=>noneWord
  | some v=>emit v

def pinCost {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Option (Fin h)→ℕ
  | none=>noneWord.length+2
  | some v=>v.val+(emit v).length+3

theorem pin_exec (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (p:Option (Fin h)) (tail:Word) (s:Store (Fin 5)) (hs:s 0=optCode p++tail) :
    Executes o (pin noneWord emit) s (pinCost noneWord emit p)
      (update (update s 0 tail) 2 (mask noneWord emit p++s 2)) := by
  cases p with
  | none =>
    have he := literal_exec (o:=o) (update s 0 tail) (2:Fin 5) noneWord
    have hh := Executes.zero (o:=o) (a:=Block.skip)
      (c:=select (List.ofFn emit)) (show s 0=false::tail by simpa [optCode] using hs) he
    convert hh using 1; simp [pin,pinCost,mask]
    omega
  | some v =>
    let j : Fin (List.ofFn emit).length := ⟨v.val,by simp⟩
    let t := update s 0 (unary v.val++tail)
    have he := select_exec o (List.ofFn emit) j tail t (by simp [t,j])
    have hh := Executes.one (o:=o) (a:=Block.skip) (b:=Block.literal 2 noneWord)
      (show s 0=true::(unary v.val++tail) by simpa [optCode,vertexCode] using hs) he
    convert hh using 1 <;> simp [pin,pinCost,mask,t,j]
    omega

def pins {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Block (Fin 5) :=
  .loop 1 .skip (pin noneWord emit)

def pinsCost {h:ℕ} (noneWord:Word) (emit:Fin h→Word) (ps:List (Option (Fin h))) : ℕ :=
  (ps.map (fun p=>pinCost noneWord emit p+1)).sum+1

theorem pins_exec (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (ps:List (Option (Fin h))) (tail:Word) (s:Store (Fin 5))
    (hs:s 0=ps.flatMap optCode++tail) (hc:s 1=List.replicate ps.length true) :
    Executes o (pins noneWord emit) s (pinsCost noneWord emit ps)
      (update (update (update s 1 []) 0 tail) 2
        (ps.reverse.flatMap (mask noneWord emit)++s 2)) := by
  induction ps generalizing s with
  | nil =>
    have he := Executes.done (o:=o) (a:=Block.skip) (b:=pin noneWord emit) hc
    have hout : update (update (update s 1 []) 0 tail) 2 (s 2)=s := by
      simp only [List.flatMap_nil,List.nil_append] at hs
      simp only [List.length_nil,List.replicate_zero] at hc
      simp [←hs,←hc]
    simpa only [pins,pinsCost,List.map_nil,List.sum_nil,Nat.zero_add,
      List.reverse_nil,List.flatMap_nil,List.nil_append,hout] using he
  | cons p ps ih =>
    let a := update s 1 (List.replicate ps.length true)
    let b := update (update a 0 (ps.flatMap optCode++tail)) 2
      (mask noneWord emit p++a 2)
    have h₁ := pin_exec o noneWord emit p (ps.flatMap optCode++tail) a
      (by simpa [a,List.append_assoc] using hs)
    have h₂ := ih b (by simp [b]) (by simp [b,a])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂
    have hout : update (update (update b 1 []) 0 tail) 2
        (ps.reverse.flatMap (mask noneWord emit)++b 2) =
        update (update (update s 1 []) 0 tail) 2
        ((p::ps).reverse.flatMap (mask noneWord emit)++s 2) := by
      funext j
      by_cases h0:j=0
      · subst j; simp
      · by_cases h1:j=1
        · subst j; simp [b,a]
        · by_cases h2:j=2
          · subst j; simp [b,a,List.flatMap_append,List.append_assoc]
          · simp [b,a,h0,h1,h2]
    rw [hout] at he
    convert he using 1; simp [pinsCost]
    omega


def decode {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Block (Fin 5) :=
  .seq HomGraphRowScan.parse (pins noneWord emit)

noncomputable def machine {h:ℕ} (noneWord:Word) (emit:Fin h→Word) : Machine :=
  (decode noneWord emit).machine 0 2

/-- Literal decoding of the actual full graph/pin encoding. The graph is unrestricted.
Output blocks occur in reverse vertex order, as stated, and retain each pin's label. -/
theorem machine_encode (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (g:Pins simpleGraphSignature h) :
    (machine noneWord emit).execute o
      (4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+
        pinsCost noneWord emit (List.ofFn g.fixAt)+11)
      (g.encode [()]) =
      some ((List.ofFn g.fixAt).reverse.flatMap (mask noneWord emit)) := by
  let rs := g.query.rows ()
  let tail := (List.ofFn g.fixAt).flatMap optCode
  let s : Store (Fin 5) := update (fun _=>[]) 0 (g.encode [()])
  let a := update (update s 0 (unary rs.length++(rs.flatMap rowCode++tail)))
    1 (List.replicate g.query.vertices true)
  let b := update (update a 0 (rs.flatMap rowCode++tail))
    2 (List.replicate rs.length true)
  have hc : g.encode [()]=unary g.query.vertices++
      (unary rs.length++(rs.flatMap rowCode++tail)) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,rs,tail,List.append_assoc]
  have h₁ : Executes o (.token (0:Fin 5) 1 4) s (4*g.query.vertices+5) a := by
    simpa [a,s] using token_exec (o:=o) (0:Fin 5) 1 4 (by decide) (by decide)
      (by decide) g.query.vertices _ s (by simp [s,hc]) (by simp [s])
  have h₂ : Executes o (.token (0:Fin 5) 2 4) a (4*rs.length+5) b := by
    simpa [b,a,s] using token_exec (o:=o) (0:Fin 5) 2 4 (by decide) (by decide)
      (by decide) rs.length _ a (by simp [a]) (by simp [a,s])
  have h₃ := HomGraphRowScan.rows_exec o rs tail b (by simp [b]) (by simp [b])
    (by simp [b,a,s]) (by simp [b,a,s])
  let c := update (update b 2 []) 0 tail
  have h₄ := pins_exec o noneWord emit (List.ofFn g.fixAt) [] c
    (by simp [c,tail]) (by simp [c,b,a,List.length_ofFn])
  have he := (Executes.seq (Executes.seq h₁ (Executes.seq h₂ h₃)) h₄).machine
    (inp:=0) (out:=2)
  have hn : 4*g.query.vertices+5+(4*rs.length+5+HomGraphRowScan.cost rs)+
      pinsCost noneWord emit (List.ofFn g.fixAt)+1 =
      4*g.query.vertices+4*rs.length+HomGraphRowScan.cost rs+
      pinsCost noneWord emit (List.ofFn g.fixAt)+11 := by omega
  rw [hn] at he
  simpa [machine,decode,HomGraphRowScan.parse,c,b] using he

theorem pinsCost_le {h:ℕ} (noneWord:Word) (emit:Fin h→Word) (L:ℕ)
    (hn:noneWord.length≤L) (he:∀v,(emit v).length≤L) (ps:List (Option (Fin h))) :
    pinsCost noneWord emit ps ≤ (h+L+4)*ps.length+1 := by
  induction ps with
  | nil => simp [pinsCost]
  | cons p ps ih =>
    have hp : pinCost noneWord emit p+1≤h+L+4 := by
      cases p with
      | none => simp only [pinCost]; omega
      | some v => have hv:=v.isLt; have hh:=he v; simp only [pinCost]; omega
    simp only [pinsCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

theorem machine_quadratic (o:Word→Option ℕ) {h:ℕ} (noneWord:Word) (emit:Fin h→Word)
    (L:ℕ) (hn:noneWord.length≤L) (he:∀v,(emit v).length≤L)
    (g:Pins simpleGraphSignature h) :
    (machine noneWord emit).execute o ((60+h+L)*(1+(g.encode [()]).length)^2)
      (g.encode [()]) =
      some ((List.ofFn g.fixAt).reverse.flatMap (mask noneWord emit)) := by
  have hs := input_size_le [()] g
  have hr : rowCount [()] g.query.rows=(g.query.rows ()).length := by simp [rowCount]
  rw [hr] at hs
  have hv : g.query.vertices ≤ (g.encode [()]).length := by omega
  have hm : (g.query.rows ()).length ≤ (g.encode [()]).length := by omega
  have hh := Nat.mul_le_mul hv hm
  have hc := HomGraphRowScan.cost_le (g.query.rows ())
  have hp := pinsCost_le noneWord emit L hn he (List.ofFn g.fixAt)
  simp only [List.length_ofFn] at hp
  have hb : 4*g.query.vertices+4*(g.query.rows ()).length+
      HomGraphRowScan.cost (g.query.rows ())+pinsCost noneWord emit (List.ofFn g.fixAt)+11 ≤
      (60+h+L)*(1+(g.encode [()]).length)^2 := by
    have hx := Nat.mul_le_mul_left (h+L+4) hv
    have hy : (g.encode [()]).length ≤ (1+(g.encode [()]).length)^2 := by nlinarith
    have hz := Nat.mul_le_mul_left (h+L) hy
    nlinarith
  have hx := (machine noneWord emit).execute_mono o
    (4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+
      pinsCost noneWord emit (List.ofFn g.fixAt)+11)
    ((60+h+L)*(1+(g.encode [()]).length)^2-
      (4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+
      pinsCost noneWord emit (List.ofFn g.fixAt)+11)) _ _
    (machine_encode o noneWord emit g)
  rwa [Nat.add_sub_of_le hb] at hx


def allows {h:ℕ} (p:Option (Fin h)) : Word :=
  List.ofFn (fun v:Fin h=>p.elim true (fun w=>decide (v=w)))

theorem allows_get {h:ℕ} (p:Option (Fin h)) (v:Fin h) :
    (allows p)[v.val]'(by simp [allows])=true ↔
      p=none ∨ p=some v := by
  cases p with
  | none => simp [allows]
  | some w => simp [allows,eq_comm]

noncomputable def allowedMachine (h:ℕ) : Machine :=
  machine (List.replicate h true) (fun v:Fin h=>List.ofFn (fun w:Fin h=>decide (w=v)))

/-- Each original vertex gets its full Boolean permitted-host-color row. Fixed h
is compiled into the finite control; the source graph and pins remain variable. -/
theorem allowedMachine_encode (o:Word→Option ℕ) (h:ℕ) (g:Pins simpleGraphSignature h) :
    (allowedMachine h).execute o ((60+2*h)*(1+(g.encode [()]).length)^2)
      (g.encode [()]) =
      some ((List.ofFn g.fixAt).reverse.flatMap allows) := by
  have he := machine_quadratic o (List.replicate h true)
    (fun v:Fin h=>List.ofFn (fun w:Fin h=>decide (w=v))) h
    (by simp) (by intro v; simp) g
  have hmask : mask (List.replicate h true)
      (fun v:Fin h=>List.ofFn (fun w:Fin h=>decide (w=v)))=allows := by
    funext p
    cases p with
    | none => simp [mask,allows,List.ofFn_const]
    | some v => rfl
  rw [hmask] at he
  convert he using 1; simp [allowedMachine]
  ring

end HomPinDecoder
#print axioms HomPinDecoder.machine_encode
#print axioms HomPinDecoder.machine_quadratic
#print axioms HomPinDecoder.allows_get
#print axioms HomPinDecoder.allowedMachine_encode
