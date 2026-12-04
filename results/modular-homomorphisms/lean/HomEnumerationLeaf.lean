import HomEnumerationOracleLeaf

namespace HomHardness.Blocks.CounterScan.QueryLeaf
open Function HomTransfer HomRelCode HomRelDigits HomDigits HomDigitLabels
open HomDigitLabels.RowMachine HomDigitLabels.CopyTable HomDigitLabels.QueryMachine
variable {P : Type} [DecidableEq P] {b h : ℕ} {sig : Signature.{0}}
variable {o : Word → Option ℕ}

def answer (bad acc : P) (tagWord : Word) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1)) : Block (Tape b P) :=
  let good := prefixedLookup (.inl out) (.inl master) (.inr acc) tagWord B M table
  let fail := Block.seq (.erase (.inr bad)) (.erase (.inl out))
  .branch (.inr bad) good fail fail

def leaf (saved vertex bad rem acc : P) (symbols : List sig.Symbol)
    (pairs : Fin b → Fin h × Fin h) (tagWord : Word) (B M : ℕ)
    (table : ℕ → ℕ → Fin (M+1)) : Block (Tape b P) :=
  .seq (preparedPins saved vertex bad rem symbols pairs)
    (.seq (.erase cursor) (answer bad acc tagWord B M table))

theorem answer_success (u : Fin b → ℕ) (word : Word) (f : Store P)
    (bad acc : P) (tagWord : Word) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1))
    (a r : ℕ) (hb : f bad=[]) (ha : f acc=unary a) (ham : a≤M) (hr : r≤B)
    (ho : o (tagWord++word)=some r) :
    ∃ k≤2*word.length+tagWord.length+2*M+B+10,
      Executes o (answer bad acc tagWord B M table)
        (frame (σ u word.reverse [] 0 [] 0) f) k
        (frame (σ u [] [] 0 [] 0) (update f acc (unary (table a r).val))) := by
  obtain ⟨k,hk,he⟩ := prefixedLookup_exec (o:=o) (.inl out : Tape b P) (.inl master) (.inr acc)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    tagWord B M table (frame (σ u word.reverse [] 0 [] 0) f) word a r ham hr rfl rfl ha ho
  rw [frame_update,upd_out,frame_update,upd_master,frame_update_right] at he
  exact ⟨1+k,by omega,Executes.empty hb he⟩

def sourceCost (x : Input sig) (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) (symbols : List sig.Symbol) : ℕ :=
  5*(x.encode symbols++((List.ofFn v).flatMap optCode++[])).length+2+
    HomDigitLabels.QueryMachine.work g x.rows symbols ((List.ofFn v).flatMap optCode++[])+
    (5*x.vertices+2+PinPhysical.fuel b h x.vertices)

theorem leaf_success (x : Input sig) (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) (symbols : List sig.Symbol) (pin : Word)
    (f : Store P) (saved vertex bad rem acc : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hs : f saved=x.encode symbols++(List.ofFn v).flatMap optCode)
    (hv : f vertex=Physical.ones x.vertices) (hb : f bad=[]) (hr : f rem=[])
    (hp : PinArray.pinWord g v=some pin) (tagWord : Word) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1))
    (a r : ℕ) (ha : f acc=unary a) (ham : a≤M) (hrb : r≤B)
    (ho : o (tagWord++(HomDigitLabels.QueryMachine.query g x.rows).encode symbols++pin)=some r) :
    ∃ k≤sourceCost x g v symbols+(2*x.vertices+1)+
        (2*((HomDigitLabels.QueryMachine.query g x.rows).encode symbols++pin).length+tagWord.length+2*M+B+10),
      Executes o (leaf saved vertex bad rem acc symbols (fun i=>((g i).low,(g i).high)) tagWord B M table)
        (frame (σ (fun i=>(g i).coordinate) [] [] 0 [] 0) f) k
        (frame (σ (fun i=>(g i).coordinate) [] [] 0 [] 0)
          (update f acc (unary (table a r).val))) := by
  let qword := (HomDigitLabels.QueryMachine.query g x.rows).encode symbols
  obtain ⟨k,hk,he⟩ := preparedPins_normal (o:=o) x g v symbols [] f saved vertex bad rem hvr hbr
    (by simpa only [List.append_nil] using hs) hv hb hr
  have hp' : PinPhysical.results g v qword.reverse []=(pin.reverse++qword.reverse,[]) :=
    PinPhysical.batchResult_some (List.ofFn (PinArray.segmentWord g v)) pin qword.reverse [] hp
  have hf : update f bad []=f := by rw [←hb]; exact update_eq_self _ _
  rw [hp'] at he
  simp only [Prod.fst,Prod.snd,hf] at he
  have hc := clearCursor_exec (o:=o) x.vertices (fun i=>(g i).coordinate)
    (pin.reverse++qword.reverse) [] f
  obtain ⟨j,hj,hjexec⟩ := answer_success (o:=o) (fun i=>(g i).coordinate) (qword++pin) f
    bad acc tagWord B M table a r hb ha ham hrb (by simpa only [List.append_assoc] using ho)
  simp only [List.reverse_append] at hjexec
  refine ⟨k+((2*x.vertices+1)+j),?_,Executes.seq he (Executes.seq hc hjexec)⟩
  change k+((2*x.vertices+1)+j)≤_
  have hk' : k≤sourceCost x g v symbols := hk
  dsimp only [qword] at hj
  omega

theorem answer_conflict (u : Fin b → ℕ) (word : Word) (f : Store P)
    (bad acc : P) (tagWord : Word) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1)) (hb : f bad≠[]) :
    ∃ k≤2*(f bad).length+2*word.length+3,
      Executes o (answer bad acc tagWord B M table)
        (frame (σ u word [] 0 [] 0) f) k
        (frame (σ u [] [] 0 [] 0) (update f bad [])) := by
  cases heq : f bad with
  | nil => exact False.elim (hb heq)
  | cons bit rest =>
    let s := frame (σ u word [] 0 [] 0) f
    have h₁ := erase_exec (o:=o) (.inr bad : Tape b P) rest
      (update s (.inr bad) rest) (by simp)
    simp only [update_idem] at h₁
    rw [show update s (.inr bad) []=frame (σ u word [] 0 [] 0) (update f bad []) from
      frame_update_right _ _ _ _] at h₁
    have h₂ := erase_exec (o:=o) (.inl out : Tape b P) word
      (frame (σ u word [] 0 [] 0) (update f bad [])) rfl
    rw [frame_update,upd_out] at h₂
    have hrun := Executes.seq h₁ h₂
    refine ⟨1+((2*rest.length+1)+(2*word.length+1)),?_,?_⟩
    · simp only [heq,List.length_cons]
      omega
    · cases bit with
      | false => exact Executes.zero heq hrun
      | true => exact Executes.one heq hrun

theorem leaf_conflict (x : Input sig) (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) (symbols : List sig.Symbol)
    (f : Store P) (saved vertex bad rem acc : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hs : f saved=x.encode symbols++(List.ofFn v).flatMap optCode)
    (hv : f vertex=Physical.ones x.vertices) (hb : f bad=[]) (hr : f rem=[])
    (hp : PinArray.pinWord g v=none) (tagWord : Word) (B M : ℕ) (table : ℕ → ℕ → Fin (M+1)) :
    let result := PinPhysical.results g v ((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse []
    ∃ k≤sourceCost x g v symbols+(2*x.vertices+1)+(2*result.2.length+2*result.1.length+3),
      Executes o (leaf saved vertex bad rem acc symbols (fun i=>((g i).low,(g i).high)) tagWord B M table)
        (frame (σ (fun i=>(g i).coordinate) [] [] 0 [] 0) f) k
        (frame (σ (fun i=>(g i).coordinate) [] [] 0 [] 0) f) := by
  let result := PinPhysical.results g v ((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse []
  obtain ⟨k,hk,he⟩ := preparedPins_normal (o:=o) x g v symbols [] f saved vertex bad rem hvr hbr
    (by simpa only [List.append_nil] using hs) hv hb hr
  have hc := clearCursor_exec (o:=o) x.vertices (fun i=>(g i).coordinate) result.1 [] (update f bad result.2)
  have hbad : result.2≠[] := PinPhysical.batchResult_conflict
    (List.ofFn (PinArray.segmentWord g v)) _ [] hp
  obtain ⟨j,hj,hjexec⟩ := answer_conflict (o:=o) (fun i=>(g i).coordinate) result.1
    (update f bad result.2) bad acc tagWord B M table (by simpa using hbad)
  have hf : update f bad []=f := by rw [←hb]; exact update_eq_self _ _
  simp only [update_self,update_idem,hf] at hj hjexec
  refine ⟨k+((2*x.vertices+1)+j),?_,Executes.seq he (Executes.seq hc hjexec)⟩
  have hk' : k≤sourceCost x g v symbols := hk
  dsimp only [result] at hj
  omega

end HomHardness.Blocks.CounterScan.QueryLeaf
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.leaf_success

#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.leaf_conflict
