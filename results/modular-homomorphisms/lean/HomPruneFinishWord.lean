import HomPruneFilterScan
import HomPrunePinScan

namespace HomPruneFinishWord
open HomHardness HomHardness.Blocks HomRelCode Function

def assemble : Block (Fin 16) :=
  .seq (.move 2 0) (.seq (.move 7 0) (.seq (.push 0 false)
    (.seq (.move 9 0) (.seq (.push 0 false) (.move 5 0)))))

def assembleCost (n m:ℕ) (rs ps:Word) : ℕ :=
  (2*ps.length+1)+(2*rs.length+1)+1+(2*m+1)+1+(2*n+1)
def assembled (n m:ℕ) (rs ps:Word) : Word := unary n++unary m++rs++ps

theorem assemble_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (n m:ℕ) (rs ps:Word) (h0:s 0=[]) (h2:s 2=ps.reverse)
    (h7:s 7=rs.reverse) (h9:s 9=List.replicate m true)
    (h5:s 5=List.replicate n true) :
    Executes o assemble s (assembleCost n m rs ps)
      (update (update (update (update (update s 2 []) 7 []) 9 []) 5 [])
        0 (assembled n m rs ps)) := by
  let a:=update (update s 2 []) 0 ps
  let b:=update (update a 7 []) 0 (rs++ps)
  let c:=update b 0 (false::(rs++ps))
  let d:=update (update c 9 []) 0 (unary m++rs++ps)
  let e:=update d 0 (false::(unary m++rs++ps))
  have h1:Executes o (.move (2:Fin 16) 0) s (2*ps.length+1) a := by
    simpa [a,h0] using move_exec (o:=o) (2:Fin 16) 0 (by decide) ps.reverse s h2
  have h2':Executes o (.move (7:Fin 16) 0) a (2*rs.length+1) b := by
    simpa [b,a] using move_exec (o:=o) (7:Fin 16) 0 (by decide) rs.reverse a (by simp [a,h7])
  have h3:Executes o (.push (0:Fin 16) false) b 1 c := by
    simpa [c,b] using Executes.push (o:=o) (0:Fin 16) false b
  have h4:Executes o (.move (9:Fin 16) 0) c (2*m+1) d := by
    simpa [d,c,b,a,unary,List.reverse_replicate,List.append_assoc] using
      move_exec (o:=o) (9:Fin 16) 0 (by decide) (List.replicate m true) c (by simp [c,b,a,h9])
  have h5':Executes o (.push (0:Fin 16) false) d 1 e := by
    simpa [e,d] using Executes.push (o:=o) (0:Fin 16) false d
  have h6:Executes o (.move (5:Fin 16) 0) e (2*n+1)
      (update (update (update (update (update s 2 []) 7 []) 9 []) 5 [])
        0 (assembled n m rs ps)) := by
    have he:=move_exec (o:=o) (5:Fin 16) 0 (by decide) (List.replicate n true) e
      (by simp [e,d,c,b,a,h5])
    convert he using 1
    · simp
    · funext k
      fin_cases k <;> simp [e,d,c,b,a,assembled,unary,List.reverse_replicate,List.append_assoc]
  convert Executes.seq h1 (Executes.seq h2' (Executes.seq h3 (Executes.seq h4 (Executes.seq h5' h6)))) using 1
  unfold assembleCost
  omega

/-- Literal joined filter, pin transformer, and output encoder. The forcing table
is the separate immutable-drop neighbourhood table supplied by ForceScan. -/
def finish {h:ℕ} (word:Bool→Option (Fin h)→Word)
    (bad:Bool→Option (Fin h)→Bool) : Block (Fin 16) :=
  .seq HomPruneFilterWord.scan (.seq (.erase 0) (.seq (.move 1 8) (.seq (.move 8 0)
    (.seq (.copy 5 1 14) (.seq (HomPrunePinWord.scan word bad) assemble)))))

def pinWord {h k:ℕ} (drop:Fin h→Bool) (recode:Fin h→Fin k) (parent:Fin k)
    (b:Bool) (p:Option (Fin h)) : Word :=
  (optCode (HomPrunePinWord.newPin drop recode parent b p)).reverse


def finishCost {h k n:ℕ} (rewritePin:Bool→Option (Fin h)→Option (Fin k))
    (es:List (Bool×Option (Fin h))) (rs:List (Fin 2→Fin n)) (drop:Fin n→Bool) : ℕ :=
  HomPruneFilterWord.scanCost rs+(2*n+1)+
    2*(2*(es.flatMap (fun e=>optCode e.2)).length+1)+(5*n+2)+
    HomPrunePinWord.scanCost (fun b p=>(optCode (rewritePin b p)).reverse) es+
    assembleCost n (HomPruneFilterWord.kept drop rs).length
      ((HomPruneFilterWord.kept drop rs).flatMap rowCode)
      (es.flatMap (fun e=>optCode (rewritePin e.1 e.2)))

theorem finish_exec (o:Word→Option ℕ) {h k n:ℕ}
    (rewritePin:Bool→Option (Fin h)→Option (Fin k))
    (bad:Bool→Option (Fin h)→Bool) (es:List (Bool×Option (Fin h)))
    (rs:List (Fin 2→Fin n)) (drop:Fin n→Bool) (s:Store (Fin 16))
    (hlen:es.length=n) (hs:s 0=HomPruneForceWord.bits drop)
    (hr:s 1=rs.flatMap rowCode++es.flatMap (fun e=>optCode e.2))
    (hf:s 6=es.map Prod.fst) (hc:s 11=List.replicate rs.length true)
    (hn:s 5=List.replicate n true)
    (hempty:∀j:Fin 16,j∈([2,3,4,7,8,9,10,12,13,14]:List (Fin 16))→s j=[]) :
    ∃ N v, Executes o
      (finish (fun b p=>(optCode (rewritePin b p)).reverse) bad) s N v ∧
      N=finishCost rewritePin es rs drop ∧
      v 0=assembled n (HomPruneFilterWord.kept drop rs).length
        ((HomPruneFilterWord.kept drop rs).flatMap rowCode)
        (es.flatMap (fun e=>optCode (rewritePin e.1 e.2))) ∧
      v 15=HomPrunePinWord.flags bad es++HomPruneFilterWord.conflicts drop rs++s 15 := by
  let word:=fun b p=>(optCode (rewritePin b p)).reverse
  let ps:=es.flatMap (fun e=>optCode e.2)
  let out:=es.flatMap (fun e=>optCode (rewritePin e.1 e.2))
  let kept:=HomPruneFilterWord.kept drop rs
  let a:=HomPruneFilterWord.scanResult s drop rs ps
  have h1:Executes o HomPruneFilterWord.scan s (HomPruneFilterWord.scanCost rs) a :=
    HomPruneFilterWord.scan_exec o rs drop ps s hs hr hc
      (hempty 2 (by simp)) (hempty 3 (by simp)) (hempty 4 (by simp))
      (hempty 10 (by simp)) (hempty 12 (by simp)) (hempty 13 (by simp)) (hempty 14 (by simp))
  let b:=update a 0 []
  have h2:Executes o (.erase (0:Fin 16)) a (2*n+1) b := by
    simpa [a,HomPruneFilterWord.scanResult,hs,HomPruneForceWord.bits] using
      erase_exec (o:=o) (0:Fin 16) (HomPruneForceWord.bits drop) a (by simp [a,HomPruneFilterWord.scanResult,hs])
  let c:=update (update b 1 []) 8 ps.reverse
  have h3:Executes o (.move (1:Fin 16) 8) b (2*ps.length+1) c := by
    simpa [c,b,a,HomPruneFilterWord.scanResult,hempty 8 (by simp)] using
      move_exec (o:=o) (1:Fin 16) 8 (by decide) ps b (by simp [b,a,HomPruneFilterWord.scanResult])
  let d:=update (update c 8 []) 0 ps
  have h4:Executes o (.move (8:Fin 16) 0) c (2*ps.length+1) d := by
    simpa [d,c,b] using move_exec (o:=o) (8:Fin 16) 0 (by decide) ps.reverse c (by simp [c])
  let e:=update d 1 (List.replicate n true)
  have h5:Executes o (.copy (5:Fin 16) 1 14) d (5*n+2) e := by
    simpa [e,d,c,b,a,HomPruneFilterWord.scanResult,hn] using
      copy_exec (o:=o) (5:Fin 16) 1 14 (by decide) (by decide) (by decide) d
        (by simp [d,c,b,a,HomPruneFilterWord.scanResult,hempty 14 (by simp)])
  let f:=HomPrunePinWord.scanResult e word bad es [] []
  have h6:Executes o (HomPrunePinWord.scan word bad) e
      (HomPrunePinWord.scanCost word es) f :=
    HomPrunePinWord.scan_exec o word bad es [] [] e
      (by simp [e,d,ps]) (by simp [e,d,c,b,a,HomPruneFilterWord.scanResult,hf]) (by simp [e,hlen])
  have hout:f 2=out.reverse := by
    simp [f,HomPrunePinWord.scanResult,e,d,c,b,a,HomPruneFilterWord.scanResult,
      hempty 2 (by simp),out,word,List.reverse_flatMap,Function.comp_def]
  have h7:=assemble_exec o f n kept.length (kept.flatMap rowCode) out
    (by simp [f,HomPrunePinWord.scanResult]) hout
    (by simp [f,HomPrunePinWord.scanResult,e,d,c,b,a,HomPruneFilterWord.scanResult,kept,hempty 7 (by simp)])
    (by simp [f,HomPrunePinWord.scanResult,e,d,c,b,a,HomPruneFilterWord.scanResult,kept,hempty 9 (by simp)])
    (by simp [f,HomPrunePinWord.scanResult,e,d,c,b,a,HomPruneFilterWord.scanResult,hn])
  have he:=Executes.seq h1 (Executes.seq h2 (Executes.seq h3
    (Executes.seq h4 (Executes.seq h5 (Executes.seq h6 h7)))))
  refine ⟨_,_,he,?_,?_,?_⟩
  · dsimp [finishCost,ps,word,out,kept]
    omega
  · simp [out,kept]
  · simp [f,HomPrunePinWord.scanResult,e,d,c,b,a,HomPruneFilterWord.scanResult,List.append_assoc]
end HomPruneFinishWord
