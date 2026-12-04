import HomMachineBanks
import HomZeroSplit
import HomAnchorTypedTables

/-! The protected tape banks of the pinned-to-unpinned anchor machine. -/
namespace HomAnchorAssembler
open HomTransfer HomHardness HomHardness.Blocks HomRelCode HomDenseNumbering HomAnchorDense
open HomQueryTables HomAnchorTables HomMachineBanks Function
variable {sig : Signature.{0}} {n h : ℕ} {o : Word → Option ℕ}
abbrev Z := HomDigitLabels.CopyTable.T 0
abbrev D := HomAnchorMachine.Tape
abbrev R := HomAnchorRowMap.Bank
abbrev Bus := Z ⊕ (D ⊕ R)
abbrev za : Bus := .inl HomDigitLabels.CopyTable.master
abbrev zo : Bus := .inl HomDigitLabels.CopyTable.out
abbrev ds : Bus := .inr (.inl .source)
abbrev dr : Bus := .inr (.inl .rank)
abbrev dout : Bus := .inr (.inl .output)
abbrev dt : Bus := .inr (.inl .tmp)
abbrev rd : Bus := .inr (.inr (.inl .dict))
abbrev rs : Bus := .inr (.inr HomAnchorRowMap.src)
abbrev ro : Bus := .inr (.inr HomAnchorRowMap.out)
abbrev zstore (z w : Word) : Store Z := HomDigitLabels.CopyTable.σ Fin.elim0 w [] 0 z 0
def bank (z w s : Word) (k : ℕ) (a d x y : Word) : Store Bus :=
  join (zstore z w) (join (HomAnchorMachine.state s k a) (HomAnchorRowMap.state d x y 0))

theorem row_dict (d x y d' : Word) :
    update (HomAnchorRowMap.state d x y 0) (.inl .dict) d'=HomAnchorRowMap.state d' x y 0 := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def sourceIn (S : Rows sig n) : Input sig := ⟨n, fun r => (S r).map Vector.get⟩
def pinTail (pins : HomQueryTables.Pins n (Fin h)) : Word :=
  (List.ofFn (fun i => lookupPin i pins)).flatMap optCode
def sourcePins (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) : HomRelCode.Pins sig h :=
  ⟨sourceIn S,fun i => lookupPin i pins⟩
def hostCount (F : Finset (Finset (Fin h))) := (representatives (hostEdges F)).length
def total (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :=
  hostCount F+(freeVertices pins).length
def wordDict (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :=
  HomAnchorRowMap.dict (freeLabel pins F)
def splitFuel (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (symbols : List sig.Symbol) :=
  HomDigitLabels.QueryMachine.work (HomZeroSplit.emptyGuess n) (sourceIn S).rows symbols (pinTail pins)
def splitBlock (symbols : List sig.Symbol) : Block Bus :=
  (HomDigitLabels.QueryMachine.program 0 symbols).reindex Sum.inl

theorem split (S : Rows sig n) (pins : HomQueryTables.Pins n (Fin h)) (symbols : List sig.Symbol) :
    Executes o (splitBlock symbols)
      (bank ((sourcePins S pins).encode symbols) [] [] 0 [] [] [] [])
      (splitFuel S pins symbols)
      (bank (pinTail pins) ((sourceIn S).encode symbols).reverse [] 0 [] [] [] []) := by
  have he := run_left (HomZeroSplit.split_exec (o := o) (sourceIn S) symbols (pinTail pins) [])
    (join (HomAnchorMachine.state [] 0 []) (HomAnchorRowMap.state [] [] [] 0))
  simpa only [List.append_nil] using he

theorem move_pins (w p : Word) :
    Executes o (hand za ds dt) (bank p w [] 0 [] [] [] []) (4*p.length+2)
      (bank [] w p 0 [] [] [] []) := by
  have he := hand_exec (o := o) za ds dt (by decide) (by decide) (by decide)
    (bank p w [] 0 [] [] [] []) p rfl rfl rfl
  simpa only [bank,za,ds,upd_left,upd_right,HomDigitLabels.CopyTable.upd_master,
    HomAnchorMachine.write_src] using he

theorem init_rank (p w : Word) (k : ℕ) :
    Executes o (.literal dr (HomAnchorMachine.ones k)) (bank [] w p 0 [] [] [] [])
      (k+1) (bank [] w p k [] [] [] []) := by
  have he := literal_exec (o := o) (bank [] w p 0 [] [] [] []) dr (HomAnchorMachine.ones k)
  change Executes _ _ _ _ (update _ dr (HomAnchorMachine.ones k++[])) at he
  have hl : (HomAnchorMachine.ones k).length=k := List.length_replicate ..
  simpa only [bank,dr,List.append_nil,upd_right,upd_left,HomAnchorMachine.write_rank,
    hl] using he

noncomputable def dictBlock (F : Finset (Finset (Fin h))) : Block Bus :=
  ((HomAnchorMachine.dictionary h (HomAnchorMachine.fixedRank F)).reindex
    (Sum.inl : D → D ⊕ R)).reindex Sum.inr
noncomputable def dictFuel (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :=
  HomAnchorMachine.cost (HomAnchorMachine.fixedRank F) (hostCount F) (HomAnchorMachine.pinListNat pins)

theorem make_dict (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) (w : Word) :
    Executes o (dictBlock F) (bank [] w (pinTail pins) (hostCount F) [] [] [] [])
      (dictFuel pins F) (bank [] w [] (total pins F) (wordDict pins F).reverse [] [] []) := by
  have he := run_right (run_left (HomAnchorMachine.physical_dictionary (o := o) pins F [])
    (HomAnchorRowMap.state [] [] [] 0)) (zstore [] w)
  simpa only [List.append_nil] using he

theorem move_source (w d : Word) (k : ℕ) :
    Executes o (.move zo rs) (bank [] w.reverse [] k d [] [] []) (2*w.length+1)
      (bank [] [] [] k d [] w []) := by
  have he := move_exec (o := o) zo rs (by decide) w.reverse (bank [] w.reverse [] k d [] [] []) rfl
  change Executes _ _ _ _ (update (update _ zo []) rs (w.reverse.reverse++[])) at he
  simpa only [bank,zo,rs,List.reverse_reverse,List.append_nil,List.length_reverse,upd_left,upd_right,
    HomDigitLabels.CopyTable.upd_out,HomAnchorRowMap.upd_src] using he

theorem move_dict (w d : Word) (k : ℕ) :
    Executes o (.move dout rd) (bank [] [] [] k d.reverse [] w []) (2*d.length+1)
      (bank [] [] [] k [] d w []) := by
  have he := move_exec (o := o) dout rd (by decide) d.reverse (bank [] [] [] k d.reverse [] w []) rfl
  change Executes _ _ _ _ (update (update _ dout []) rd (d.reverse.reverse++[])) at he
  simpa only [bank,dout,rd,List.reverse_reverse,List.append_nil,List.length_reverse,
    upd_right,upd_left,HomAnchorMachine.write_output,row_dict] using he

theorem move_tally (w d : Word) (k : ℕ) :
    Executes o (.move dr ro) (bank [] [] [] k [] d w []) (2*k+1)
      (bank [] [] [] 0 [] d w (HomAnchorMachine.ones k)) := by
  have he := move_exec (o := o) dr ro (by decide) (HomAnchorMachine.ones k) (bank [] [] [] k [] d w []) rfl
  change Executes _ _ _ _ (update (update _ dr (HomAnchorMachine.ones 0)) ro
    ((HomAnchorMachine.ones k).reverse++[])) at he
  have hr : (HomAnchorMachine.ones k).reverse=HomAnchorMachine.ones k := List.reverse_replicate ..
  have hl : (HomAnchorMachine.ones k).length=k := List.length_replicate ..
  simpa only [bank,dr,ro,List.append_nil,hr,hl,upd_right,upd_left,HomAnchorMachine.write_rank,
    HomAnchorRowMap.upd_out] using he

theorem end_header (w d : Word) (k : ℕ) :
    Executes o (.push ro false) (bank [] [] [] 0 [] d w (HomAnchorMachine.ones k)) 1
      (bank [] [] [] 0 [] d w (unary k).reverse) := by
  have he := Executes.push (o := o) ro false (bank [] [] [] 0 [] d w (HomAnchorMachine.ones k))
  change Executes _ _ _ _ (update _ ro (false::HomAnchorMachine.ones k)) at he
  simpa only [bank,ro,upd_right,HomAnchorRowMap.upd_out,unary,List.reverse_append,
    List.reverse_singleton,List.reverse_replicate,HomAnchorMachine.ones,List.singleton_append] using he

end HomAnchorAssembler
#print axioms HomAnchorAssembler.split
#print axioms HomAnchorAssembler.make_dict
#print axioms HomAnchorAssembler.move_tally
