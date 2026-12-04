import HomPruneCleanup
set_option maxHeartbeats 300000
namespace HomPruneWord
open HomTransfer HomExplicitSAT HomRelCode HomHardness

def cleaned {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (g:Pins simpleGraphSignature h) :
 Pins simpleGraphSignature k where
 query := { vertices := g.query.vertices
            rows := fun _=>HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop drop g) (g.query.rows ()) }
 fixAt := fun v=>rewritePin (force drop g v) (g.fixAt v)

def zeroInput (k:ℕ) : Pins simpleGraphSignature k where
 query := {vertices:=1,rows:=fun _=>[fun _=>0]}
 fixAt := fun _=>none

theorem cleaned_encode {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (g:Pins simpleGraphSignature h) :
 (cleaned drop rewritePin g).encode [()]=outputWord drop rewritePin g := by
 have hp : (List.ofFn (fun v=>rewritePin (force drop g v) (g.fixAt v))) =
   (entries drop g).map (fun e=>rewritePin e.1 e.2) := by
   simp [entries,List.map_ofFn,Function.comp_def]
 simp only [cleaned,Pins.encode,Input.encode,codeRows,tableCode,outputWord,
   HomPruneFinishWord.assembled,List.flatMap_cons,List.flatMap_nil,List.append_nil]
 rw [hp]
 simp only [List.flatMap_map,Function.comp_def,List.append_assoc]

theorem zeroInput_encode (k:ℕ) : (zeroInput k).encode [()]=zeroWord := by
 rfl

def cleanupInput {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool)
 (g:Pins simpleGraphSignature h) : Pins simpleGraphSignature k :=
 if badFlags drop bad g=[] then cleaned drop rewritePin g else zeroInput k

theorem cleanupInput_encode {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool)
 (g:Pins simpleGraphSignature h) :
 (cleanupInput drop rewritePin bad g).encode [()]=
 if badFlags drop bad g=[] then outputWord drop rewritePin g else zeroWord := by
 unfold cleanupInput
 split <;> simp_all [cleaned_encode,zeroInput_encode]

theorem polyWordMap {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool) :
 PolyWordMap (Pins.encode [()]) (Pins.encode [()]) (cleanupInput drop rewritePin bad) := by
 refine ⟨cleanupMachine drop rewritePin bad,6*h+12*k+1520,2,?_⟩
 intro g
 rw [cleanupInput_encode]
 exact cleanupMachine_quadratic (fun _=>none) drop rewritePin bad g

end HomPruneWord
