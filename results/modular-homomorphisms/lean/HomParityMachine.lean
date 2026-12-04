import HomParityRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace HomPhysicalParity
open HomHardness HomHardness.Blocks HomPhysicalSweep Function HomRelCode HomTransfer

def algorithm : Block (Fin 16) :=
  .seq (.token 1 15 10) (.seq (.copy 1 5 8)
    (.seq (.token 1 11 10) (.seq (.token 1 9 10)
      (.seq doubleN (.seq rows (.seq (.erase 1)
        (.seq rootInit Undirected.repeatedTailScan)))))))

noncomputable def machine : Machine := algorithm.machine 1 0

def result (rs:List (Fin 2→Fin n)) (a:Fin n) : Word :=
  bits ((Undirected.sweep (coverRows rs))^[2*n] (rootBits (liftVertex a false)))

def cost {h:ℕ} (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) : ℕ :=
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  (4*(2*a.val)+5)+(5*(g.encode [()]).length+2)+(4*n+5)+(4*rs.length+5)+
    (10*n+4)+rowsCost rs+(2*tail.length+1)+(7*(2*n)+10*(2*a.val)+12)+
    ((2*n)*(Undirected.tailPassCost (coverRows rs) []+1)+1)+1

theorem algorithm_encode (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) :
    ∃t:Store (Fin 16),
      Executes o algorithm
        (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) (cost g a-1) t ∧
      t 0=result (g.query.rows ()) a ∧ t 5=g.encode [()] := by
  let n:=g.query.vertices
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let suffix:=rs.flatMap rowCode++tail
  have hg:g.encode [()]=unary n++(unary rs.length++suffix) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,n,rs,tail,suffix,List.append_assoc]
  let s:Store (Fin 16):=update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])
  let b:=update (update s 1 (g.encode [()])) 15 (List.replicate (2*a.val) true)
  let c:=update b 5 (g.encode [()])
  let d:=update (update c 1 (unary rs.length++suffix)) 11 (List.replicate n true)
  let e:=update (update d 1 suffix) 9 (List.replicate rs.length true)
  let f:=update e 11 (List.replicate (2*n) true)
  let j:=update (update (update (update f 9 []) 1 tail) 6
    ((coverRows rs).flatMap rowCode)) 7 (List.replicate (2*rs.length) true)
  let k:=update j 1 []
  let l:=update k 0 (bits (rootBits (liftVertex a false)))
  let t:=update (update l 11 []) 0 (result rs a)
  have h₁:Executes o (.token (1:Fin 16) 15 10) s (4*(2*a.val)+5) b := by
    simpa [b,s] using token_exec (o:=o) (1:Fin 16) 15 10
      (by decide) (by decide) (by decide) (2*a.val) (g.encode [()]) s
      (by simp [s]) (by simp [s])
  have h₂:Executes o (.copy (1:Fin 16) 5 8) b (5*(g.encode [()]).length+2) c := by
    simpa [c,b,s] using copy_exec (o:=o) (1:Fin 16) 5 8
      (by decide) (by decide) (by decide) b (by simp [b,s])
  have h₃:Executes o (.token (1:Fin 16) 11 10) c (4*n+5) d := by
    simpa [d,c,b,s] using token_exec (o:=o) (1:Fin 16) 11 10
      (by decide) (by decide) (by decide) n (unary rs.length++suffix) c
      (by simp [c,b,hg]) (by simp [c,b,s])
  have h₄:Executes o (.token (1:Fin 16) 9 10) d (4*rs.length+5) e := by
    simpa [e,d,c,b,s] using token_exec (o:=o) (1:Fin 16) 9 10
      (by decide) (by decide) (by decide) rs.length suffix d
      (by simp [d]) (by simp [d,c,b,s])
  have h₅:Executes o doubleN e (10*n+4) f := by
    exact doubleN_exec o n e (by simp [e,d]) (by simp [e,d,c,b,s])
      (by simp [e,d,c,b,s])
  have h₆:Executes o rows f (rowsCost rs) j := by
    simpa [j,f,e,d,c,b,s] using rows_exec o rs tail f (by simp [f,e,suffix])
      (by simp [f,e]) (by simp [f,e,d,c,b,s]) (by simp [f,e,d,c,b,s])
      (by simp [f,e,d,c,b,s]) (by simp [f,e,d,c,b,s]) (by simp [f,e,d,c,b,s])
  have h₇:Executes o (.erase (1:Fin 16)) j (2*tail.length+1) k := by
    exact erase_exec (o:=o) (1:Fin 16) tail j (by simp [j])
  have h₈:Executes o rootInit k (7*(2*n)+10*(2*a.val)+12) l := by
    simpa [l,liftVertex] using rootInit_exec o (liftVertex a false) k
      (by simp [k,j,f,n]) (by simp [k,j,f,e,d,c,b])
      (by simp [k,j,f,e,d,c,b,s]) (by simp [k,j,f,e,d,c,b,s])
      (by simp [k,j,f,e,d,c,b,s]) (by simp [k,j,f,e,d,c,b,s])
      (by simp [k,j,f,e,d,c,b,s])
  have h₉:Executes o Undirected.repeatedTailScan l
      ((2*n)*(Undirected.tailPassCost (coverRows rs) []+1)+1) t := by
    exact Undirected.repeatedTailScan_exec o (coverRows rs) [] (2*n)
      (rootBits (liftVertex a false)) l (by simp [l])
      (by simp [l,k]) (by simp [l,k,j,f,e,d,c,b,s])
      (by simp [l,k,j,f,e,d,c,b,s]) (by simp [l,k,j,f,e,d,c,b,s])
      (by simp [l,k,j]) (by simp [l,k,j,coverRows_length])
      (by simp [l,k,j,f,e,d,c,b,s]) (by simp [l,k,j])
      (by simp [l,k,j,f,e,d,c,b,s]) (by simp [l,k,j,f])
      (by simp [l,k,j,f,e,d,c,b,s]) (by simp [l,k,j,f,e,d,c,b,s])
      (by simp [l,k,j,f,e,d,c,b,s])
  refine ⟨t,?_,?_,?_⟩
  · have hh:=Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄
      (Executes.seq h₅ (Executes.seq h₆ (Executes.seq h₇ (Executes.seq h₈ h₉)))))))
    convert hh using 1
    dsimp [cost,n,rs,tail] at *
    omega
  · simp [t,rs]
  · simp [t,l,k,j,f,e,d,c,b]

theorem machine_encode (o:Word→Option ℕ) {h:ℕ}
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) :
    machine.execute o (cost g a) (unary (2*a.val)++g.encode [()]) =
      some (result (g.query.rows ()) a) := by
  obtain ⟨t,ht,ho,_⟩:=algorithm_encode o g a
  have hm:=ht.machine (inp:=1) (out:=0)
  have hc:cost g a-1+1=cost g a := by dsimp [cost]
  simpa [machine,ho,hc] using hm

theorem result_reach (rs:List (Fin 2→Fin n)) (a v:Fin n) (b:Bool) :
    (result rs a)[(liftVertex v b).val]?=some true ↔
      (Undirected.graph (coverRows rs)).Reachable (liftVertex a false) (liftVertex v b) := by
  simp only [result,bits,List.getElem?_ofFn]
  rw [dif_pos (liftVertex v b).isLt]
  simpa using Undirected.sweep_reachability (coverRows rs) (liftVertex a false) (liftVertex v b)
end HomPhysicalParity
#print axioms HomPhysicalParity.machine_encode
#print axioms HomPhysicalParity.result_reach
