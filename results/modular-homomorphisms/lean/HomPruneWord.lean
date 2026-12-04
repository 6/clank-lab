import HomPruneInputWord
import HomPruneIsolation

namespace HomPruneWord
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomExplicitSAT Function

def force {h:ℕ} (drop:Fin h→Bool) (g:Pins simpleGraphSignature h) : Fin g.query.vertices→Bool :=
 HomPruneForceWord.sweep (g.query.rows ()) (HomPruneInputWord.sourceDrop drop g) (fun _=>false)

def entries {h:ℕ} (drop:Fin h→Bool) (g:Pins simpleGraphSignature h) :=
 List.ofFn (fun v:Fin g.query.vertices=>(force drop g v,g.fixAt v))

def step {h k:ℕ} (drop:Fin h→Bool) (rewritePin:Bool→Option (Fin h)→Option (Fin k))
    (bad:Bool→Option (Fin h)→Bool) : Block (Fin 16) :=
 .seq (HomPruneInputWord.start drop) (.seq HomPrunePrepareWord.prepare
   (HomPruneFinishWord.finish (fun b p=>(optCode (rewritePin b p)).reverse) bad))

def stepCost {h k:ℕ} (drop:Fin h→Bool) (rewritePin:Bool→Option (Fin h)→Option (Fin k))
    (g:Pins simpleGraphSignature h) : ℕ :=
 HomPruneInputWord.startCost drop g+
 HomPrunePrepareWord.prepareCost g.query.vertices (g.query.rows ()) ((List.ofFn g.fixAt).flatMap optCode)+
 HomPruneFinishWord.finishCost rewritePin (entries drop g) (g.query.rows ()) (HomPruneInputWord.sourceDrop drop g)

theorem step_exec (o:Word→Option ℕ) {h k:ℕ} (drop:Fin h→Bool)
    (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool)
    (g:Pins simpleGraphSignature h) (s:Store (Fin 16)) (hin:s 0=g.encode [()])
    (hempty:∀j:Fin 16,j≠0→s j=[]) :
    ∃ N v, Executes o (step drop rewritePin bad) s N v ∧ N=stepCost drop rewritePin g ∧
      v 0=HomPruneFinishWord.assembled g.query.vertices
        (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())).length
        ((HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())).flatMap rowCode)
        ((entries drop g).flatMap (fun e=>optCode (rewritePin e.1 e.2))) ∧
      v 15=HomPrunePinWord.flags bad (entries drop g)++
        HomPruneFilterWord.conflicts (HomPruneInputWord.sourceDrop drop g) (g.query.rows ()) := by
  let a:=HomPruneInputWord.started drop g s
  obtain ⟨Na,ha,hNa⟩:=HomPruneInputWord.start_exec o drop g s hin hempty
  obtain ⟨Nb,hb,hNb⟩:=HomPrunePrepareWord.prepare_exec o a
    (HomPruneInputWord.sourceDrop drop g) (g.query.rows ()) ((List.ofFn g.fixAt).flatMap optCode)
    (by simp [a,HomPruneInputWord.started]) (by simp [a,HomPruneInputWord.started])
    (by simp [a,HomPruneInputWord.started]) (by simp [a,HomPruneInputWord.started]) (by
      intro j hj
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [a,HomPruneInputWord.started,hempty])
  let b:=HomPrunePrepareWord.result a (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())
  have hp:(entries drop g).flatMap (fun e=>optCode e.2)=(List.ofFn g.fixAt).flatMap optCode := by
    rw [←List.flatMap_map Prod.snd optCode (entries drop g)]
    simp [entries,List.map_ofFn,Function.comp_def]
  have hf:(entries drop g).map Prod.fst=HomPruneForceWord.bits (force drop g) := by
    simp [entries,HomPruneForceWord.bits,List.map_ofFn,Function.comp_def]
  obtain ⟨Nc,v,hc,hNc,hout,hbad⟩:=HomPruneFinishWord.finish_exec o rewritePin bad (entries drop g)
    (g.query.rows ()) (HomPruneInputWord.sourceDrop drop g) b (by simp [entries])
    (by simp [b,HomPrunePrepareWord.result,a,HomPruneInputWord.started])
    (by simp [b,HomPrunePrepareWord.result,a,HomPruneInputWord.started,hp])
    (by simp [b,HomPrunePrepareWord.result,hf,force])
    (by simp [b,HomPrunePrepareWord.result])
    (by simp [b,HomPrunePrepareWord.result,a,HomPruneInputWord.started]) (by
      intro j hj
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [b,HomPrunePrepareWord.result,a,HomPruneInputWord.started,hempty])
  refine ⟨_,v,Executes.seq ha (Executes.seq hb hc),by simp [stepCost,←hNa,←hNb,←hNc];omega,hout,?_⟩
  simpa [b,HomPrunePrepareWord.result,a,HomPruneInputWord.started,hempty 15 (by decide)] using hbad

end HomPruneWord
