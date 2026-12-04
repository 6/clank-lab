import HomStandardSweepMain
set_option maxHeartbeats 600000
namespace HomPhysicalSweep.Undirected
open HomHardness HomHardness.Blocks Function

def swapRow (r:Fin 2→Fin n) : Fin 2→Fin n := fun b=>if b=0 then r 1 else r 0
@[simp] theorem swapRow_zero (r:Fin 2→Fin n) : swapRow r 0=r 1 := by simp [swapRow]
@[simp] theorem swapRow_one (r:Fin 2→Fin n) : swapRow r 1=r 0 := by simp [swapRow]
def advance (x:Fin n→Bool) (r:Fin 2→Fin n) : Fin n→Bool :=
  HomPhysicalSweep.advance (HomPhysicalSweep.advance x r) (swapRow r)

def row : Block (Fin 16) :=
  .seq (.token 1 2 10) (.seq (.token 1 3 10)
    (.seq (.copy 2 12 14) (.seq (.copy 3 13 14)
      (.seq propagate (.seq (.move 13 2) (.seq (.move 12 3) propagate))))))

theorem row_bits_exec (o:Word→Option ℕ) (s:Store (Fin 16))
    (x:Fin n→Bool) (r:Fin 2→Fin n) (tail:Word)
    (hs:s 0=bits x) (hr:s 1=HomRelCode.rowCode r++tail)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o row s (21*((r 0).val+(r 1).val)+42)
      (update (update s 1 tail) 0 (bits (advance x r))) := by
  let i:=(r 0).val
  let j:=(r 1).val
  let a:=update (update s 1 (unary j++tail)) 2 (List.replicate i true)
  let b:=update (update a 1 tail) 3 (List.replicate j true)
  let c:=update b 12 (List.replicate i true)
  let d:=update c 13 (List.replicate j true)
  let y:=HomPhysicalSweep.advance x r
  let e:=update (update (update d 2 []) 3 []) 0 (bits y)
  let f:=update (update e 13 []) 2 (List.replicate j true)
  let g:=update (update f 12 []) 3 (List.replicate i true)
  have h₁:Executes o (.token (1:Fin 16) 2 10) s (4*i+5) a := by
    simpa [a,h₂,i,j] using token_exec (o:=o) (1:Fin 16) 2 10
      (by decide) (by decide) (by decide) i _ s
      (by simpa [HomGraphRowScan.rowCode_pair,List.append_assoc,i,j] using hr) h₁₀
  have h₂':Executes o (.token (1:Fin 16) 3 10) a (4*j+5) b := by
    simpa [a,b,h₃] using token_exec (o:=o) (1:Fin 16) 3 10
      (by decide) (by decide) (by decide) j tail a (by simp [a]) (by simp [a,h₁₀])
  have h₃':Executes o (.copy (2:Fin 16) 12 14) b (5*i+2) c := by
    simpa [c,b,a,h12] using copy_exec (o:=o) (2:Fin 16) 12 14
      (by decide) (by decide) (by decide) b (by simp [b,a,h14])
  have h₄':Executes o (.copy (3:Fin 16) 13 14) c (5*j+2) d := by
    simpa [d,c,b,a,h13] using copy_exec (o:=o) (3:Fin 16) 13 14
      (by decide) (by decide) (by decide) c (by simp [c,b,a,h14])
  let qi:Fin (bits x).length:=⟨i,by simp [bits,i]⟩
  let qj:Fin (bits x).length:=⟨j,by simp [bits,j]⟩
  have hx:relax (bits x) qi qj=bits y := by
    rw [bits_advance]; simp [relax,bits,qi,qj,y,i,j]
  have h₅:Executes o propagate d (5*(i+j)+13) e := by
    simpa [e,hx,qi,qj] using propagate_indexed o d (bits x) qi qj
      (by simp [d,c,b,a,hs]) (by simp [d,c,b,a,qi])
      (by simp [d,c,b,qj]) (by simp [d,c,b,a,h₄])
  have h₆:Executes o (.move (13:Fin 16) 2) e (2*j+1) f := by
    simpa [f,e,d,c,b,a] using move_exec (o:=o) (13:Fin 16) 2 (by decide)
      (List.replicate j true) e (by simp [e,d])
  have h₇:Executes o (.move (12:Fin 16) 3) f (2*i+1) g := by
    simpa [g,f,e,d,c,b,a] using move_exec (o:=o) (12:Fin 16) 3 (by decide)
      (List.replicate i true) f (by simp [f,e,d,c])
  let qj':Fin (bits y).length:=⟨j,by simp [bits,j]⟩
  let qi':Fin (bits y).length:=⟨i,by simp [bits,i]⟩
  have hy:relax (bits y) qj' qi'=bits (advance x r) := by
    change relax (bits y) qj' qi'=bits (HomPhysicalSweep.advance y (swapRow r))
    conv_rhs => rw [bits_advance]
    simp [relax,bits,qj',qi',i,j]
  have h₈:=propagate_indexed o g (bits y) qj' qi'
    (by simp [g,f,e]) (by simp [g,f,qj']) (by simp [g,qi']) (by simp [g,f,e,d,c,b,a,h₄])
  rw [hy] at h₈
  have hout:update (update (update g 2 []) 3 []) 0 (bits (advance x r))=
      update (update s 1 tail) 0 (bits (advance x r)) := by
    funext k
    fin_cases k <;> simp_all [g,f,e,d,c,b,a]
  rw [hout] at h₈
  have hh:=Executes.seq h₁ (Executes.seq h₂' (Executes.seq h₃'
    (Executes.seq h₄' (Executes.seq h₅ (Executes.seq h₆ (Executes.seq h₇ h₈))))))
  convert hh using 1
  dsimp [qi',qj']
  omega
end HomPhysicalSweep.Undirected
#print axioms HomPhysicalSweep.Undirected.row_bits_exec
