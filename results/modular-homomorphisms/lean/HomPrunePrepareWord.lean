import HomPruneForceScan
import HomPruneFinishWord

namespace HomPrunePrepareWord
open HomHardness HomHardness.Blocks HomRelCode Function

theorem replicate_commute (n:ℕ) (b:Bool) (w:Word) :
    List.replicate n b++b::w=b::(List.replicate n b++w) := by
  induction n with
  | zero=>simp
  | succ n ih=>simpa [List.replicate_succ] using congrArg (List.cons b) ih

def initForce : Block (Fin 16) := .loop 12 (.push 6 false) (.push 6 false)
theorem initForce_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (n:ℕ)
    (hn:s 12=List.replicate n true) :
    Executes o initForce s (2*n+1)
      (update (update s 12 []) 6 (List.replicate n false++s 6)) := by
  induction n generalizing s with
  | zero=>
    have hh:=Executes.done (o:=o) (a:=Block.push (6:Fin 16) false) (b:=Block.push 6 false)
      (by simpa using hn)
    have h12:s 12=[] := by simpa using hn
    have hu:update (update s 12 []) 6 (s 6)=s := by
      funext k
      by_cases h:k=12 <;> by_cases h':k=6 <;> (try subst k) <;> simp_all
    simpa [initForce,hu] using hh
  | succ n ih=>
    let a:=update s 12 (List.replicate n true)
    let b:=update a 6 (false::s 6)
    have h1:Executes o (.push (6:Fin 16) false) a 1 b := by
      simpa [a,b] using Executes.push (o:=o) (6:Fin 16) false a
    have h2:=ih b (by simp [b,a])
    have hh:=Executes.loopOne (o:=o) (a:=Block.push (6:Fin 16) false)
      (by simpa [List.replicate_succ] using hn) h1 h2
    convert hh using 1
    · omega
    · funext k
      fin_cases k <;> simp [a,b,List.replicate_succ,replicate_commute]

def prepare : Block (Fin 16) :=
  .seq (.copy 1 8 14) (.seq (.copy 9 11 14) (.seq (.copy 5 12 14)
  (.seq initForce (.seq HomPruneForceWord.scan (.seq (.erase 1)
    (.seq (.move 8 7) (.move 7 1)))))))

def result (s:Store (Fin 16)) (drop:Fin n→Bool) (rs:List (Fin 2→Fin n)) : Store (Fin 16) :=
  update (update (update s 9 []) 11 (List.replicate rs.length true))
    6 (HomPruneForceWord.bits (HomPruneForceWord.sweep rs drop (fun _=>false)))

def prepareCost (n:ℕ) (rs:List (Fin 2→Fin n)) (pins:Word) : ℕ :=
 (5*(rs.flatMap rowCode++pins).length+2)+(5*rs.length+2)+(5*n+2)+(2*n+1)+
 HomPruneForceWord.scanCost rs+(2*pins.length+1)+
 2*(2*(rs.flatMap rowCode++pins).length+1)

theorem prepare_exec (o:Word→Option ℕ) (s:Store (Fin 16)) (drop:Fin n→Bool)
    (rs:List (Fin 2→Fin n)) (pins:Word)
    (h0:s 0=HomPruneForceWord.bits drop)
    (h1:s 1=rs.flatMap rowCode++pins) (h5:s 5=List.replicate n true)
    (h9:s 9=List.replicate rs.length true)
    (hempty:∀j:Fin 16,j∈([2,3,4,6,7,8,10,11,12,13,14]:List (Fin 16))→s j=[]) :
    ∃ N, Executes o prepare s N (result s drop rs) ∧ N=prepareCost n rs pins := by
  let w:=rs.flatMap rowCode++pins
  let a:=update s 8 w
  have ha:Executes o (.copy (1:Fin 16) 8 14) s (5*w.length+2) a := by
    simpa [a,w,h1,hempty 8 (by simp)] using
      copy_exec (o:=o) (1:Fin 16) 8 14 (by decide) (by decide) (by decide) s (hempty 14 (by simp))
  let b:=update a 11 (List.replicate rs.length true)
  have hb:Executes o (.copy (9:Fin 16) 11 14) a (5*rs.length+2) b := by
    simpa [b,a,h9,hempty 11 (by simp)] using
      copy_exec (o:=o) (9:Fin 16) 11 14 (by decide) (by decide) (by decide) a (by simp [a,hempty 14 (by simp)])
  let c:=update b 12 (List.replicate n true)
  have hc:Executes o (.copy (5:Fin 16) 12 14) b (5*n+2) c := by
    simpa [c,b,a,h5,hempty 12 (by simp)] using
      copy_exec (o:=o) (5:Fin 16) 12 14 (by decide) (by decide) (by decide) b (by simp [b,a,hempty 14 (by simp)])
  let d:=update (update c 12 []) 6 (List.replicate n false)
  have hd:Executes o initForce c (2*n+1) d := by
    simpa [d,c,b,a,hempty 6 (by simp)] using initForce_exec o c n (by simp [c])
  let e:=update (update (update d 9 []) 1 pins) 6
    (HomPruneForceWord.bits (HomPruneForceWord.sweep rs drop (fun _=>false)))
  have he:Executes o HomPruneForceWord.scan d (HomPruneForceWord.scanCost rs) e :=
    HomPruneForceWord.scan_exec o rs drop (fun _=>false) pins d
      (by simp [d,c,b,a,h0]) (by simp [d,HomPruneForceWord.bits,List.ofFn_const])
      (by simp [d,c,b,a,h1]) (by simp [d,c,b,a,h9])
      (by simp [d,c,b,a,hempty 2 (by simp)])
      (by simp [d,c,b,a,hempty 3 (by simp)])
      (by simp [d,c,b,a,hempty 4 (by simp)])
      (by simp [d,c,b,a,hempty 10 (by simp)])
      (by simp [d,c,b,a,hempty 12 (by simp)])
      (by simp [d,c,b,a,hempty 13 (by simp)])
      (by simp [d,c,b,a,hempty 14 (by simp)])
  let f:=update e 1 []
  have hf:=erase_exec (o:=o) (1:Fin 16) pins e (by simp [e])
  let g:=update (update f 8 []) 7 w.reverse
  have hg:Executes o (.move (8:Fin 16) 7) f (2*w.length+1) g := by
    simpa [g,f,e,d,c,b,a,hempty 7 (by simp)] using
      move_exec (o:=o) (8:Fin 16) 7 (by decide) w f (by simp [f,e,d,c,b,a])
  have hh:Executes o (.move (7:Fin 16) 1) g (2*w.length+1) (result s drop rs) := by
    have hh':=move_exec (o:=o) (7:Fin 16) 1 (by decide) w.reverse g (by simp [g])
    convert hh' using 1
    · simp
    · funext k
      fin_cases k <;> simp [result,g,f,e,d,c,b,a,w,h1,hempty 6 (by simp),
        hempty 7 (by simp),hempty 8 (by simp),hempty 11 (by simp),hempty 12 (by simp)]
  refine ⟨_,Executes.seq ha (Executes.seq hb (Executes.seq hc (Executes.seq hd
    (Executes.seq he (Executes.seq hf (Executes.seq hg hh)))))),?_⟩
  dsimp [prepareCost,w]
  omega

end HomPrunePrepareWord
