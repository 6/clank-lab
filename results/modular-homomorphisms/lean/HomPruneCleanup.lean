import HomPruneWordCost

namespace HomPruneWord
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomExplicitSAT Function

/-- One vertex, one self-loop row, and one absent pin. -/
def zeroWord : Word := [true,false,true,false,false,false,false]
def resolve : Block (Fin 16) :=
 .branch 15 .skip (.seq (.erase 0) (.literal 0 zeroWord))
   (.seq (.erase 0) (.literal 0 zeroWord))

theorem resolve_exec (o:Word→Option ℕ) (s:Store (Fin 16)) :
 ∃N v, Executes o resolve s N v ∧ N≤2*(s 0).length+10 ∧
  v 0=if s 15=[] then s 0 else zeroWord := by
 cases hs:s 15 with
 | nil=>exact ⟨2,s,Executes.empty hs (Executes.skip s),by omega,by simp [hs]⟩
 | cons b bs=>
   let a:=update s 15 bs
   let u:=update a 0 []
   have he:=erase_exec (o:=o) (0:Fin 16) (s 0) a (by simp [a])
   have hl:=literal_exec (o:=o) u (0:Fin 16) zeroWord
   have h:=Executes.seq he hl
   have ho:(update u 0 (zeroWord++u 0)) 0=zeroWord := by simp [u]
   cases b with
   | false=>exact ⟨_,_,Executes.zero hs h,by simp [zeroWord];omega,by simpa [hs] using ho⟩
   | true=>exact ⟨_,_,Executes.one hs h,by simp [zeroWord];omega,by simpa [hs] using ho⟩

noncomputable def cleanupMachine {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool) : Machine :=
 (Block.seq (step drop rewritePin bad) resolve).machine 0 0

def outputWord {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (g:Pins simpleGraphSignature h) : Word :=
 HomPruneFinishWord.assembled g.query.vertices
  (HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())).length
  ((HomPruneFilterWord.kept (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())).flatMap rowCode)
  ((entries drop g).flatMap (fun e=>optCode (rewritePin e.1 e.2)))

def badFlags {h:ℕ} (drop:Fin h→Bool) (bad:Bool→Option (Fin h)→Bool)
 (g:Pins simpleGraphSignature h) : Word :=
 HomPrunePinWord.flags bad (entries drop g)++
 HomPruneFilterWord.conflicts (HomPruneInputWord.sourceDrop drop g) (g.query.rows ())

theorem output_length_le {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (g:Pins simpleGraphSignature h) :
 (outputWord drop rewritePin g).length≤stepCost drop rewritePin g := by
 dsimp [outputWord,stepCost,HomPruneFinishWord.assembled,HomPruneFinishWord.finishCost,
   HomPruneFinishWord.assembleCost]
 simp only [List.length_append,unary,List.length_cons,List.length_replicate,List.length_nil]
 omega

theorem cleanupMachine_quadratic (o:Word→Option ℕ) {h k:ℕ} (drop:Fin h→Bool)
 (rewritePin:Bool→Option (Fin h)→Option (Fin k)) (bad:Bool→Option (Fin h)→Bool)
 (g:Pins simpleGraphSignature h) :
 (cleanupMachine drop rewritePin bad).execute o
   ((6*h+12*k+1520)*(1+(g.encode [()]).length)^2) (g.encode [()])=
 some (if badFlags drop bad g=[] then outputWord drop rewritePin g else zeroWord) := by
 let s:Store (Fin 16):=update (fun _=>[]) 0 (g.encode [()])
 obtain ⟨N,v,he,hN,hout,hbad⟩:=step_exec o drop rewritePin bad g s (by simp [s])
   (by intro j hj;simp [s,hj])
 obtain ⟨M,u,hr,hM,hu⟩:=resolve_exec o v
 have hh:Executes o (.seq (step drop rewritePin bad) resolve) s (N+M) u := Executes.seq he hr
 have hm:=hh.machine (inp:=0) (out:=0)
 have hflags:v 15=badFlags drop bad g := hbad
 have hw:v 0=outputWord drop rewritePin g := hout
 have hres:u 0=if badFlags drop bad g=[] then outputWord drop rewritePin g else zeroWord := by
   simpa [hflags,hw] using hu
 rw [hres] at hm
 have hc:=stepCost_quadratic drop rewritePin g
 have hl:=output_length_le drop rewritePin g
 have hb:N+M+1≤(6*h+12*k+1520)*(1+(g.encode [()]).length)^2 := by
   rw [hw] at hM
   have hq:1≤(1+(g.encode [()]).length)^2 := by
     simp only [pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
     omega
   nlinarith only [hc,hl,hM,hN,hq]
 have ht:=(cleanupMachine drop rewritePin bad).execute_mono o (N+M+1)
   ((6*h+12*k+1520)*(1+(g.encode [()]).length)^2-(N+M+1)) _ _ hm
 rwa [Nat.add_sub_of_le hb] at ht

end HomPruneWord
