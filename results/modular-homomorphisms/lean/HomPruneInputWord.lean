import HomPruneDecodeWord

namespace HomPruneInputWord
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomExplicitSAT Function

def dropPin {h:ℕ} (drop:Fin h→Bool) (p:Option (Fin h)) : Bool :=
  p.elim false drop

def sourceDrop {h:ℕ} (drop:Fin h→Bool) (g:Pins simpleGraphSignature h) :
    Fin g.query.vertices→Bool := fun v=>dropPin drop (g.fixAt v)

def start {h:ℕ} (drop:Fin h→Bool) : Block (Fin 16) :=
 .seq (.copy 0 8 14) (.seq (HomPruneDecodeWord.decode [false] (fun v=>[drop v]))
 (.seq (.move 2 0) (.seq (.move 8 7) (.seq (.move 7 1)
 (.seq (.token 1 5 10) (.token 1 9 10))))))

def started {h:ℕ} (drop:Fin h→Bool) (g:Pins simpleGraphSignature h)
    (s:Store (Fin 16)) : Store (Fin 16) :=
 update (update (update (update s 0 (HomPruneForceWord.bits (sourceDrop drop g)))
  1 ((g.query.rows ()).flatMap rowCode++(List.ofFn g.fixAt).flatMap optCode))
  5 (List.replicate g.query.vertices true)) 9 (List.replicate (g.query.rows ()).length true)

def startCost {h:ℕ} (drop:Fin h→Bool) (g:Pins simpleGraphSignature h) : ℕ :=
 (5*(g.encode [()]).length+2)+HomPruneDecodeWord.cost [false] (fun v=>[drop v]) g+
 (2*g.query.vertices+1)+2*(2*(g.encode [()]).length+1)+
 (4*g.query.vertices+5)+(4*(g.query.rows ()).length+5)

theorem start_exec (o:Word→Option ℕ) {h:ℕ} (drop:Fin h→Bool)
    (g:Pins simpleGraphSignature h) (s:Store (Fin 16)) (hin:s 0=g.encode [()])
    (hempty:∀j:Fin 16,j≠0→s j=[]) :
    ∃ N, Executes o (start drop) s N (started drop g s) ∧ N=startCost drop g := by
  let w:=g.encode [()]
  let a:=update s 8 w
  have ha:Executes o (.copy (0:Fin 16) 8 14) s (5*w.length+2) a := by
    simpa [a,w,hin,hempty 8 (by decide)] using copy_exec (o:=o) (0:Fin 16) 8 14
      (by decide) (by decide) (by decide) s (hempty 14 (by decide))
  let b:=update (update (update a 1 []) 0 []) 2
    ((List.ofFn g.fixAt).reverse.flatMap (HomPinDecoder.mask [false] (fun v=>[drop v])))
  have hb:Executes o (HomPruneDecodeWord.decode [false] (fun v=>[drop v])) a
      (HomPruneDecodeWord.cost [false] (fun v=>[drop v]) g) b :=
    HomPruneDecodeWord.decode16_exec o _ _ g a (by simp [a,hin]) (by
      intro j hj
      fin_cases j <;> simp_all [a,HomPruneDecodeWord.inclusion,hempty])
  have hm:∀p:Option (Fin h), HomPinDecoder.mask [false] (fun v=>[drop v]) p=[dropPin drop p] := by
    intro p
    cases p <;> rfl
  have hbits:(List.ofFn g.fixAt).reverse.flatMap (HomPinDecoder.mask [false] (fun v=>[drop v]))=
      (HomPruneForceWord.bits (sourceDrop drop g)).reverse := by
    rw [show HomPinDecoder.mask [false] (fun v=>[drop v]) = (fun p=>[dropPin drop p]) from funext hm]
    rw [←List.map_eq_flatMap]
    simp only [HomPruneForceWord.bits,List.map_reverse,List.map_ofFn]
    rfl
  let c:=update (update b 2 []) 0 (HomPruneForceWord.bits (sourceDrop drop g))
  have hc:Executes o (.move (2:Fin 16) 0) b (2*g.query.vertices+1) c := by
    have hh:=move_exec (o:=o) (2:Fin 16) 0 (by decide)
      (HomPruneForceWord.bits (sourceDrop drop g)).reverse b (by simp [b,hbits])
    simpa [c,b,HomPruneForceWord.bits] using hh
  let d:=update (update c 8 []) 7 w.reverse
  have hd:Executes o (.move (8:Fin 16) 7) c (2*w.length+1) d := by
    simpa [d,c,b,a,hempty 7 (by decide)] using
      move_exec (o:=o) (8:Fin 16) 7 (by decide) w c (by simp [c,b,a])
  let e:=update (update d 7 []) 1 w
  have he:Executes o (.move (7:Fin 16) 1) d (2*w.length+1) e := by
    simpa [e,d,c,b] using move_exec (o:=o) (7:Fin 16) 1 (by decide) w.reverse d (by simp [d])
  let rs:=g.query.rows ()
  let tail:=rs.flatMap rowCode++(List.ofFn g.fixAt).flatMap optCode
  have hw:w=unary g.query.vertices++(unary rs.length++tail) := by
    simp [w,Pins.encode,Input.encode,codeRows,tableCode,rs,tail,List.append_assoc]
  let f:=update (update e 1 (unary rs.length++tail)) 5 (List.replicate g.query.vertices true)
  have hf:Executes o (.token (1:Fin 16) 5 10) e (4*g.query.vertices+5) f := by
    simpa [f,e,d,c,b,a,hempty 5 (by decide)] using
      token_exec (o:=o) (1:Fin 16) 5 10 (by decide) (by decide) (by decide)
      g.query.vertices _ e (by simp [e,hw]) (by simp [e,d,c,b,a,hempty 10 (by decide)])
  have hg:Executes o (.token (1:Fin 16) 9 10) f (4*rs.length+5) (started drop g s) := by
    have hh:=token_exec (o:=o) (1:Fin 16) 9 10 (by decide) (by decide) (by decide)
      rs.length tail f (by simp [f]) (by simp [f,e,d,c,b,a,hempty 10 (by decide)])
    convert hh using 1
    funext j
    fin_cases j <;> simp [started,f,e,d,c,b,a,tail,rs,hempty 9 (by decide),hempty 2 (by decide),
      hempty 7 (by decide),hempty 8 (by decide)]
  refine ⟨_,Executes.seq ha (Executes.seq hb (Executes.seq hc (Executes.seq hd
    (Executes.seq he (Executes.seq hf hg))))),?_⟩
  dsimp [startCost,w,rs]
  omega

end HomPruneInputWord
