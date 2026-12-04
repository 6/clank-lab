import HomAnchorAssembler
import HomTapeLength

/-! Complete literal execution of an inverse anchor query, from the original pinned
relation word through to the standard unpinned oracle word. -/
namespace HomAnchorAssembler
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomDenseNumbering HomAnchorDense
open HomQueryTables HomAnchorTables HomMachineBanks Function
variable {sig : Signature.{0}} {n h : ℕ} {o : Word → Option ℕ}

def skipHeader : Block R := .seq (.token HomAnchorRowMap.src HomAnchorRowMap.cnt HomAnchorRowMap.flag)
  (.erase HomAnchorRowMap.cnt)

theorem skip_header (d tail w : Word) (n : ℕ) :
    Executes o skipHeader (HomAnchorRowMap.state d (unary n++tail) w 0) (6*n+6)
      (HomAnchorRowMap.state d tail w 0) := by
  open HomAnchorRowMap in
  have h₁ := token_exec (o := o) src cnt flag (by decide) (by decide) (by decide) n tail
    (state d (unary n++tail) w 0) rfl rfl
  change Executes _ _ _ _ (update (update _ HomAnchorRowMap.src tail) HomAnchorRowMap.cnt
    (HomUnaryLookup.bits n++[])) at h₁
  rw [List.append_nil,HomAnchorRowMap.upd_src,HomAnchorRowMap.upd_cnt] at h₁
  have h₂ := erase_exec (o := o) HomAnchorRowMap.cnt (HomUnaryLookup.bits n)
    (HomAnchorRowMap.state d tail w n) rfl
  change Executes _ _ _ _ (update _ HomAnchorRowMap.cnt (HomUnaryLookup.bits 0)) at h₂
  rw [HomAnchorRowMap.upd_cnt] at h₂
  have hl : (HomUnaryLookup.bits n).length=n := List.length_replicate ..
  have he := Executes.seq h₁ h₂
  rw [hl,show 4*n+5+(2*n+1)=6*n+6 by omega] at he
  exact he

def rowProgram (T : Rows sig h) (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) : Block Bus :=
  ((Block.seq skipHeader (tables T F symbols)).reindex (Sum.inr : R → D ⊕ R)).reindex Sum.inr

theorem row_stage (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    Executes o (rowProgram T F symbols)
      (bank [] [] [] 0 [] (wordDict pins F) ((sourceIn S).encode symbols) (unary (total pins F)).reverse)
      (6*n+6+work S T pins F symbols)
      (bank [] [] [] 0 [] (wordDict pins F) [] ((input S T pins F).encode symbols).reverse) := by
  have h₁ := skip_header (o := o) (wordDict pins F) (codeRows symbols (sourceIn S).rows)
    (unary (total pins F)).reverse n
  have h₂ := typed_tables (o := o) S T pins F symbols [] (unary (total pins F)).reverse
  rw [List.append_nil] at h₂
  have he := run_right (run_right (Executes.seq h₁ h₂) (HomAnchorMachine.state [] 0 [])) (zstore [] [])
  simpa only [Input.encode,List.reverse_append] using he

noncomputable def setupBlock (F : Finset (Finset (Fin h)))
    (symbols : List sig.Symbol) : Block Bus :=
  .seq (splitBlock symbols) (.seq (hand za ds dt)
    (.seq (.literal dr (HomAnchorMachine.ones (hostCount F))) (.seq (dictBlock F)
    (.seq (.move zo rs) (.seq (.move dout rd) (.seq (.move dr ro) (.push ro false)))))))

noncomputable def prefixFuel (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :=
  splitFuel S pins symbols+((4*(pinTail pins).length+2)+((hostCount F+1)+(dictFuel pins F+
  ((2*((sourceIn S).encode symbols).length+1)+((2*(wordDict pins F).length+1)+
  ((2*total pins F+1)+1))))))

theorem prefix_exec (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    Executes o (setupBlock F symbols)
      (bank ((sourcePins S pins).encode symbols) [] [] 0 [] [] [] [])
      (prefixFuel S pins F symbols)
      (bank [] [] [] 0 [] (wordDict pins F) ((sourceIn S).encode symbols) (unary (total pins F)).reverse) := by
  let w := (sourceIn S).encode symbols
  let d := wordDict pins F
  exact Executes.seq (split S pins symbols) (Executes.seq (move_pins w.reverse (pinTail pins))
    (Executes.seq (init_rank (pinTail pins) w.reverse (hostCount F))
    (Executes.seq (make_dict pins F w.reverse)
    (Executes.seq (move_source w d.reverse (total pins F)) (Executes.seq (move_dict w d (total pins F))
    (Executes.seq (move_tally w d (total pins F)) (end_header w d (total pins F))))))))

def deliver : Block Bus := .seq (.erase rd) (.move ro za)
theorem deliver_exec (d y : Word) :
    Executes o deliver (bank [] [] [] 0 [] d [] y.reverse) (2*d.length+1+(2*y.length+1))
      (bank y [] [] 0 [] [] [] []) := by
  have h₁ := erase_exec (o := o) rd d (bank [] [] [] 0 [] d [] y.reverse) rfl
  simp only [bank,rd,upd_right,row_dict] at h₁
  have h₂ := move_exec (o := o) ro za (by decide) y.reverse (bank [] [] [] 0 [] [] [] y.reverse) rfl
  change Executes _ _ _ _ (update (update _ ro []) za (y.reverse.reverse++[])) at h₂
  simpa only [bank,ro,za,upd_left,upd_right,HomAnchorRowMap.upd_out,HomDigitLabels.CopyTable.upd_master,
    List.reverse_reverse,List.length_reverse,List.append_nil] using Executes.seq h₁ h₂

noncomputable def program (T : Rows sig h) (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    Block Bus := .seq (.seq (setupBlock F symbols) (rowProgram T F symbols)) deliver
noncomputable def fullFuel (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :=
  (prefixFuel S pins F symbols+(6*n+6+work S T pins F symbols))+
  (2*(wordDict pins F).length+1+(2*((input S T pins F).encode symbols).length+1))

theorem execute (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) :
    Executes o (program T F symbols)
      (bank ((sourcePins S pins).encode symbols) [] [] 0 [] [] [] [])
      (fullFuel S T pins F symbols)
      (bank ((input S T pins F).encode symbols) [] [] 0 [] [] [] []) :=
  Executes.seq (Executes.seq (prefix_exec S pins F symbols) (row_stage S T pins F symbols))
    (deliver_exec _ _)

end HomAnchorAssembler
#print axioms HomAnchorAssembler.row_stage
#print axioms HomAnchorAssembler.execute
