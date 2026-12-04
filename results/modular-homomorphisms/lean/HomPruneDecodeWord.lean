import HomPrunePrepareWord
import HomBlockFrame

namespace HomPruneDecodeWord
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomExplicitSAT Function

def cost {h:ℕ} (nw:Word) (emit:Fin h→Word) (g:Pins simpleGraphSignature h) : ℕ :=
  4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+
    HomPinDecoder.pinsCost nw emit (List.ofFn g.fixAt)+10

theorem decode_exec (o:Word→Option ℕ) {h:ℕ} (nw:Word) (emit:Fin h→Word)
    (g:Pins simpleGraphSignature h) (s:Store (Fin 5)) (hin:s 0=g.encode [()])
    (hempty:∀j:Fin 5,j≠0→s j=[]) :
    Executes o (HomPinDecoder.decode nw emit) s (cost nw emit g)
      (update (update (update s 1 []) 0 []) 2
        ((List.ofFn g.fixAt).reverse.flatMap (HomPinDecoder.mask nw emit))) := by
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let a:=update (update s 0 (unary rs.length++(rs.flatMap rowCode++tail)))
    1 (List.replicate g.query.vertices true)
  let b:=update (update a 0 (rs.flatMap rowCode++tail)) 2 (List.replicate rs.length true)
  have hc:g.encode [()]=unary g.query.vertices++
      (unary rs.length++(rs.flatMap rowCode++tail)) := by
    simp [Pins.encode,Input.encode,codeRows,tableCode,rs,tail,List.append_assoc]
  have h1:Executes o (.token (0:Fin 5) 1 4) s (4*g.query.vertices+5) a := by
    simpa [a,hempty 1 (by decide)] using token_exec (o:=o) (0:Fin 5) 1 4 (by decide)
      (by decide) (by decide) g.query.vertices _ s (hin.trans hc) (hempty 4 (by decide))
  have h2:Executes o (.token (0:Fin 5) 2 4) a (4*rs.length+5) b := by
    simpa [b,a,hempty 2 (by decide)] using token_exec (o:=o) (0:Fin 5) 2 4 (by decide)
      (by decide) (by decide) rs.length _ a (by simp [a]) (by simp [a,hempty 4 (by decide)])
  have h3:=HomGraphRowScan.rows_exec o rs tail b (by simp [b]) (by simp [b])
    (by simp [b,a,hempty 3 (by decide)]) (by simp [b,a,hempty 4 (by decide)])
  let c:=update (update b 2 []) 0 tail
  have h4:=HomPinDecoder.pins_exec o nw emit (List.ofFn g.fixAt) [] c
    (by simp [c,tail]) (by simp [c,b,a,List.length_ofFn])
  have he:=Executes.seq (Executes.seq h1 (Executes.seq h2 h3)) h4
  convert he using 1
  · unfold cost
    dsimp [rs]
    omega
  · funext j
    fin_cases j <;> simp [c,b,a,hempty 2 (by decide)]

def inclusion (j:Fin 5) : Fin 16 := ⟨j.val,by omega⟩
theorem inclusion_injective : Injective inclusion := by intro i j h; apply Fin.ext; exact congrArg (fun v : Fin 16 => v.val) h

def decode {h:ℕ} (nw:Word) (emit:Fin h→Word) : Block (Fin 16) :=
  (HomPinDecoder.decode nw emit).reindex inclusion

theorem decode16_exec (o:Word→Option ℕ) {h:ℕ} (nw:Word) (emit:Fin h→Word)
    (g:Pins simpleGraphSignature h) (s:Store (Fin 16)) (hin:s 0=g.encode [()])
    (hempty:∀j:Fin 5,j≠0→s (inclusion j)=[]) :
    Executes o (decode nw emit) s (cost nw emit g)
      (update (update (update s 1 []) 0 []) 2
        ((List.ofFn g.fixAt).reverse.flatMap (HomPinDecoder.mask nw emit))) := by
  have he:=decode_exec o nw emit g (s∘inclusion) hin hempty
  have hh:=he.reindex inclusion inclusion_injective s
  have hs:extend inclusion (s∘inclusion) s=s := extend_eq_of_frame inclusion s _ (fun _=>rfl)
  simp only [←extend_update inclusion inclusion_injective] at hh
  simpa only [hs,decode,inclusion] using hh

end HomPruneDecodeWord
