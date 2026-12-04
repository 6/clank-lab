import HomStandardSweep
set_option maxRecDepth 4096
namespace HomPhysicalSweep
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomExplicitSAT Function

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
  have hh := (Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃
    (Executes.seq h₄ (Executes.seq h₅ h₆))))).machine (inp:=1) (out:=0)
  convert hh using 1
  simp only [standardMachine,standardSweep,standardCost,rootInitCost,Function.update_self]
  congr 1
  dsimp [n,rs,tail,suffix]
  omega

theorem standardMachine_cubic (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) :
    standardMachine.execute o (110*(1+(g.encode [()]).length)^3)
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
  have hp' : tailPassCost rs tail+1≤18*L^2+36*L+7 := by
    dsimp [tailPassCost]
    change 5*suffix.length+5*rs.length+scanCost rs+2*tail.length+5+1≤_
    nlinarith
  have hprod:=Nat.mul_le_mul hn hp'
  have hb : standardCost g ≤110*(1+L)^3 := by
    change 11*n+4*rs.length+7*suffix.length+n*(tailPassCost rs tail+1)+20≤_
    nlinarith [Nat.zero_le (L^3)]
  have hh := standardMachine.execute_mono o (standardCost g)
    (110*(1+L)^3-standardCost g) _ _ (standardMachine_encode o g)
  rwa [Nat.add_sub_of_le hb] at hh

end HomPhysicalSweep
#print axioms HomPhysicalSweep.standardMachine_encode
#print axioms HomPhysicalSweep.standardMachine_cubic
