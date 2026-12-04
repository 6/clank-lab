import HomUndirectedRow
set_option maxRecDepth 4096
namespace HomPhysicalSweep.Undirected
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomExplicitSAT Function
def scan : Block (Fin 16) := .loop 9 .skip row

def scanCost (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>21*((r 0).val+(r 1).val)+43)).sum+1

def sweep (rs:List (Fin 2→Fin n)) (x:Fin n→Bool) : Fin n→Bool :=
  rs.foldl advance x

theorem scan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (x:Fin n→Bool)
    (tail:Word) (s:Store (Fin 16)) (hs:s 0=bits x)
    (hr:s 1=rs.flatMap HomRelCode.rowCode++tail)
    (hc:s 9=List.replicate rs.length true)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o scan s (scanCost rs)
      (update (update (update s 9 []) 1 tail) 0 (bits (sweep rs x))) := by
  induction rs generalizing x s with
  | nil =>
    have he := Executes.done (o:=o) (a:=Block.skip) (b:=row) hc
    have hout : update (update (update s 9 []) 1 tail) 0 (bits x)=s := by
      simp only [List.flatMap_nil,List.nil_append] at hr
      simp only [List.length_nil,List.replicate_zero] at hc
      rw [←hs,←hr,←hc]
      simp
    simpa [scan,scanCost,sweep,hout] using he
  | cons r rs ih =>
    let a := update s 9 (List.replicate rs.length true)
    let b := update (update a 1 (rs.flatMap HomRelCode.rowCode++tail)) 0 (bits (advance x r))
    have h₁ := row_bits_exec o a x r (rs.flatMap HomRelCode.rowCode++tail)
      (by simp [a,hs]) (by simpa [a,List.append_assoc] using hr)
      (by simp [a,h₂]) (by simp [a,h₃]) (by simp [a,h₄]) (by simp [a,h₁₀])
      (by simp [a,h12]) (by simp [a,h13]) (by simp [a,h14])
    have h₂' := ih (advance x r) b (by simp [b]) (by simp [b]) (by simp [b,a])
      (by simp [b,a,h₂]) (by simp [b,a,h₃]) (by simp [b,a,h₄]) (by simp [b,a,h₁₀])
      (by simp [b,a,h12]) (by simp [b,a,h13]) (by simp [b,a,h14])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂'
    have hout : update (update (update b 9 []) 1 tail) 0
        (bits (sweep rs (advance x r))) =
        update (update (update s 9 []) 1 tail) 0 (bits (sweep (r::rs) x)) := by
      funext k
      by_cases h0:k=0 <;> by_cases h1:k=1 <;> by_cases h9:k=9 <;>
        (try subst k) <;> simp_all [b,a,sweep]
    rw [hout] at he
    convert he using 1
    simp [scanCost]
    omega

theorem scanCost_le (rs:List (Fin 2→Fin n)) :
    scanCost rs ≤ (42*n+43)*rs.length+1 := by
  induction rs with
  | nil => simp [scanCost]
  | cons r rs ih =>
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

def resetTailScan : Block (Fin 16) :=
  .seq (.copy 6 1 8) (.seq (.copy 7 9 8) (.seq scan (.erase 1)))

def tailPassCost (rs:List (Fin 2→Fin n)) (tail:Word) : ℕ :=
  5*(rs.flatMap rowCode++tail).length+5*rs.length+scanCost rs+2*tail.length+5

theorem resetTailScan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n))
    (tail:Word) (x:Fin n→Bool) (s:Store (Fin 16))
    (hs:s 0=bits x) (hi:s 1=[]) (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[])
    (he:s 6=rs.flatMap rowCode++tail) (hm:s 7=List.replicate rs.length true)
    (ht:s 8=[]) (hc:s 9=[]) (hf:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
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
    (by simp [b,a,h12]) (by simp [b,a,h13]) (by simp [b,a,h14])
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
    (hk:s 11=List.replicate k true)
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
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
      (by simp [a,h12]) (by simp [a,h13]) (by simp [a,h14])
    have hrec := ih (sweep rs x) b (by simp [b]) (by simp [b,a,hi])
      (by simp [b,a,h₂]) (by simp [b,a,h₃]) (by simp [b,a,h₄])
      (by simp [b,a,he]) (by simp [b,a,hm]) (by simp [b,a,ht])
      (by simp [b,a,hc]) (by simp [b,a,hf]) (by simp [b,a])
      (by simp [b,a,h12]) (by simp [b,a,h13]) (by simp [b,a,h14])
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

def standardSweep : Block (Fin 16) :=
  .seq (.token 1 11 10)
    (.seq (.token 1 7 10)
      (.seq (.copy 1 6 8)
        (.seq (.erase 1) (.seq rootInit repeatedTailScan))))

noncomputable def standardMachine : Machine := standardSweep.machine 1 0

def standardCost {h:ℕ} (g:Pins simpleGraphSignature h) : ℕ :=
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  11*g.query.vertices+4*rs.length+7*(rs.flatMap rowCode++tail).length+
    g.query.vertices*(tailPassCost rs tail+1)+20

/-- A literal stack machine parses every legal standard word, retains the row/pin
suffix, initializes the first-vertex mark, and performs n complete physical sweeps.
No semantic graph or Boolean-table lookup occurs in the machine. -/
theorem standardMachine_encode (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) :
    standardMachine.execute o (standardCost g) (g.encode [()]) =
      some (bits ((sweep (g.query.rows ()))^[g.query.vertices]
        (fun v=>decide (v.val=0)))) := by
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let suffix:=rs.flatMap rowCode++tail
  let s:Store (Fin 16):=update (fun _=>[]) 1 (g.encode [()])
  let a:=update (update s 1 (unary rs.length++suffix)) 11 (List.replicate n true)
  let b:=update (update a 1 suffix) 7 (List.replicate rs.length true)
  let c:=update b 6 suffix
  let d:=update c 1 []
  let e:=update d 0 (zeroBits n)
  have hc : g.encode [()]=unary n++(unary rs.length++suffix) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,n,rs,tail,suffix,List.append_assoc]
  have h₁ : Executes o (.token (1:Fin 16) 11 10) s (4*n+5) a := by
    simpa [a,s] using token_exec (o:=o) (1:Fin 16) 11 10
      (by decide) (by decide) (by decide) n _ s (by simp [s,hc]) (by simp [s])
  have h₂ : Executes o (.token (1:Fin 16) 7 10) a (4*rs.length+5) b := by
    simpa [b,a,s] using token_exec (o:=o) (1:Fin 16) 7 10
      (by decide) (by decide) (by decide) rs.length suffix a
      (by simp [a]) (by simp [a,s])
  have h₃ : Executes o (.copy (1:Fin 16) 6 8) b (5*suffix.length+2) c := by
    simpa [c,b,a,s] using copy_exec (o:=o) (1:Fin 16) 6 8
      (by decide) (by decide) (by decide) b (by simp [b,a,s])
  have h₄ := erase_exec (o:=o) (1:Fin 16) suffix c (by simp [c,b])
  have h₅ := rootInit_exec o n d
    (by simp [d,c,b,a]) (by simp [d,c,b,a,s])
    (by simp [d,c,b,a,s]) (by simp [d,c,b,a,s])
  have h₆ := repeatedTailScan_exec o rs tail n
    (fun v=>decide (v.val=0)) e
    (by change zeroBits n=bits (fun v:Fin n=>decide (v.val=0)); exact zeroBits_eq n) (by simp [e,d]) (by simp [e,d,c,b,a,s])
    (by simp [e,d,c,b,a,s]) (by simp [e,d,c,b,a,s])
    (by simp [e,d,c,suffix]) (by simp [e,d,c,b])
    (by simp [e,d,c,b,a,s]) (by simp [e,d,c,b,a,s])
    (by simp [e,d,c,b,a,s]) (by simp [e,d,c,b,a])
    (by simp [e,d,c,b,a,s]) (by simp [e,d,c,b,a,s]) (by simp [e,d,c,b,a,s])
  have hh := (Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq h₄ (Executes.seq h₅ h₆))))).machine (inp:=1) (out:=0)
  convert hh using 1
  simp only [standardMachine,standardSweep,standardCost,rootInitCost,Function.update_self]
  congr 1
  dsimp [n,rs,tail,suffix]
  omega

theorem standardMachine_cubic (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) :
    standardMachine.execute o (200*(1+(g.encode [()]).length)^3)
      (g.encode [()]) =
      some (bits ((sweep (g.query.rows ()))^[g.query.vertices]
        (fun v=>decide (v.val=0)))) := by
  let L:ℕ:=(g.encode [()]).length
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let suffix:=rs.flatMap rowCode++tail
  have hc : g.encode [()]=unary n++(unary rs.length++suffix) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,n,rs,tail,suffix,List.append_assoc]
  have hL : L=n+1+(rs.length+1+suffix.length) := by
    dsimp [L]; rw [hc]; simp [unary]; omega
  have hn:n≤L := by omega
  have hm:rs.length≤L := by omega
  have hs:suffix.length≤L := by omega
  have ht:tail.length≤L := by dsimp [suffix] at hs; simp only [List.length_append] at hs; omega
  have hnm := Nat.mul_le_mul hn hm
  have hp := scanCost_le rs
  have hp' : tailPassCost rs tail+1≤42*L^2+55*L+7 := by
    dsimp [tailPassCost]
    change 5*suffix.length+5*rs.length+scanCost rs+2*tail.length+5+1≤_
    nlinarith
  have hprod:=Nat.mul_le_mul hn hp'
  have hb : standardCost g ≤200*(1+L)^3 := by
    change 11*n+4*rs.length+7*suffix.length+n*(tailPassCost rs tail+1)+20≤_
    nlinarith [Nat.zero_le (L^3)]
  have hh := standardMachine.execute_mono o (standardCost g)
    (200*(1+L)^3-standardCost g) _ _ (standardMachine_encode o g)
  rwa [Nat.add_sub_of_le hb] at hh

end HomPhysicalSweep.Undirected
#print axioms HomPhysicalSweep.Undirected.standardMachine_encode
#print axioms HomPhysicalSweep.Undirected.standardMachine_cubic
