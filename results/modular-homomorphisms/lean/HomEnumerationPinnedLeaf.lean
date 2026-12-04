import HomEnumerationQueryLeaf
import HomDigitPinPhysical

namespace HomHardness.Blocks.CounterScan.QueryLeaf
open Function HomTransfer HomRelCode HomRelDigits HomDigits
open HomDigitLabels.RowMachine HomDigitLabels.CopyTable HomDigitLabels.QueryMachine
open HomDigitLabels
variable {P : Type} [DecidableEq P] {b h : ℕ} {sig : Signature.{0}}
variable {o : Word → Option ℕ}

def pinEmbedding (bad rem : P) : PinPhysical.Tape b → Tape b P
  | .inl t => .inl (.inl (embed t))
  | .inr j => if j=0 then .inl master else if j=1 then .inr bad else .inr rem

omit [DecidableEq P] in
theorem pinEmbedding_injective (bad rem : P) (hbr : bad≠rem) :
    Injective (pinEmbedding (b:=b) bad rem) := by
  intro ta tb hh
  rcases ta with ta|ta <;> rcases tb with tb|tb
  · simpa [pinEmbedding,embed] using hh
  · fin_cases tb <;> simp [pinEmbedding,embed] at hh
  · fin_cases ta <;> simp [pinEmbedding,embed] at hh
  · fin_cases ta <;> fin_cases tb <;> simp [pinEmbedding,hbr,Ne.symm hbr] at hh ⊢

theorem frame_update_right (s : Store (HomDigitLabels.CopyTable.T b)) (f : Store P)
    (t : P) (w : Word) :
    update (frame s f) (.inr t) w=frame s (update f t w) := by
  funext q
  cases q <;> simp [frame]

omit [DecidableEq P] in
theorem pin_initial (u : Fin b → ℕ) (w src : Word) (f : Store P) (bad rem : P)
    (n : ℕ) (hb : f bad=[]) (hr : f rem=HomDigitLabels.Physical.ones n) :
    extend (pinEmbedding bad rem) (PinPhysical.state 0 u w src [] (HomDigitLabels.Physical.ones n))
      (frame (σ u w [] 0 src 0) f) = frame (σ u w [] 0 src 0) f := by
  apply extend_eq_of_frame
  intro t
  rcases t with t|t
  · cases t <;> rfl
  · fin_cases t <;> simp [pinEmbedding,frame,σ,join,hb,hr,PinPhysical.state]

def pins (vertex bad rem : P) (pairs : Fin b → Fin h × Fin h) : Block (Tape b P) :=
  .seq (.copy (.inr vertex) (.inr rem) (.inl tmp))
    ((PinPhysical.scan pairs).reindex (pinEmbedding bad rem))

theorem pins_exec (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (w tail : Word) (f : Store P)
    (vertex bad rem : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hv : f vertex=HomDigitLabels.Physical.ones n) (hb : f bad=[]) (hr : f rem=[]) :
    ∃ k≤5*n+2+PinPhysical.fuel b h n,
      Executes o (pins vertex bad rem (fun i=>((g i).low,(g i).high)))
        (frame (σ (fun i=>(g i).coordinate) w [] 0
          ((List.ofFn v).flatMap optCode++tail) 0) f) k
        (extend (pinEmbedding bad rem)
          (PinPhysical.state n (fun i=>(g i).coordinate)
            (PinPhysical.results g v w []).1 tail (PinPhysical.results g v w []).2 [])
          (frame (σ (fun i=>(g i).coordinate) w [] 0
            ((List.ofFn v).flatMap optCode++tail) 0)
              (update f rem (HomDigitLabels.Physical.ones n)))) := by
  let src := (List.ofFn v).flatMap optCode++tail
  let u := fun i=>(g i).coordinate.val
  let f' := update f rem (HomDigitLabels.Physical.ones n)
  let s := frame (σ u w [] 0 src 0) f
  have hc := copy_exec (o:=o) (Sum.inr vertex : Tape b P) (.inr rem) (.inl tmp)
    (by simpa using hvr) (by intro e; cases e) (by intro e; cases e) s rfl
  change Executes _ _ _ (5*(f vertex).length+2)
    (update (frame (σ u w [] 0 src 0) f) (.inr rem) (f vertex++f rem)) at hc
  rw [hv,hr,List.append_nil,HomDigitLabels.Physical.ones_length,frame_update_right] at hc
  obtain ⟨k,hk,he⟩ := PinPhysical.physical_pins (o:=o) g v w tail []
  have he' := he.reindex (pinEmbedding bad rem) (pinEmbedding_injective bad rem hbr)
    (frame (σ u w [] 0 src 0) f')
  have hi := pin_initial u w src f' bad rem n
    (by simp [f',hbr,hb]) (by simp [f'])
  rw [hi] at he'
  exact ⟨5*n+2+k,by omega,Executes.seq hc he'⟩

/-- Concrete store normal form after the physical pin scan. -/
def pinStore (n : ℕ) (u : Fin b → ℕ) (w tail : Word) (f : Store P) : Store (Tape b P) :=
  frame (join (HomDigitLabels.RowMachine.store n u w [] 0) tail 0) f

theorem pin_final (u : Fin b → ℕ) (w src out tail flag : Word) (f : Store P)
    (bad rem : P) (hbr : bad≠rem) (hr : f rem=[]) (n : ℕ) :
    extend (pinEmbedding bad rem) (PinPhysical.state n u out tail flag [])
      (frame (σ u w [] 0 src 0) (update f rem (HomDigitLabels.Physical.ones n))) =
    pinStore n u out tail (update f bad flag) := by
  have hi := pinEmbedding_injective (b:=b) bad rem hbr
  funext q
  rcases q with q|q
  · rcases q with q|q
    · rcases q with q|q
      · have he := hi.extend_apply (PinPhysical.state n u out tail flag [])
          (frame (σ u w [] 0 src 0) (update f rem (HomDigitLabels.Physical.ones n))) (.inl q)
        exact he
      · have hn : ¬∃ t, pinEmbedding (b:=b) bad rem t = .inl (.inl (.inr q)) := by
          rintro ⟨t,ht⟩
          rcases t with t|t
          · simp [pinEmbedding,embed] at ht
          · fin_cases t <;> simp [pinEmbedding,master] at ht
        rw [extend_apply' _ _ _ hn]
        cases q <;> rfl
    · cases q with
      | master =>
        have he := hi.extend_apply (PinPhysical.state n u out tail flag [])
          (frame (σ u w [] 0 src 0) (update f rem (HomDigitLabels.Physical.ones n))) (.inr 0)
        exact he
      | count =>
        have hn : ¬∃ t, pinEmbedding (b:=b) bad rem t = .inl (.inr .count) := by
          rintro ⟨t,ht⟩
          rcases t with t|t
          · simp [pinEmbedding,embed] at ht
          · fin_cases t <;> simp [pinEmbedding,master] at ht
        rw [extend_apply' _ _ _ hn]
        rfl
  · by_cases hb : q=bad
    · subst q
      have he := hi.extend_apply (PinPhysical.state n u out tail flag [])
        (frame (σ u w [] 0 src 0) (update f rem (HomDigitLabels.Physical.ones n))) (.inr 1)
      simpa only [pinEmbedding, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        pinStore,frame,Sum.elim_inr,update_self,PinPhysical.state] using he
    · by_cases hq : q=rem
      · subst q
        have he := hi.extend_apply (PinPhysical.state n u out tail flag [])
          (frame (σ u w [] 0 src 0) (update f rem (HomDigitLabels.Physical.ones n))) (.inr 2)
        change _ = [] at he
        simpa only [pinEmbedding, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          pinStore,frame,Sum.elim_inr,update_of_ne (Ne.symm hbr),hr] using he
      · have hn : ¬∃ t, pinEmbedding (b:=b) bad rem t = .inr q := by
          rintro ⟨t,ht⟩
          rcases t with t|t
          · simp [pinEmbedding] at ht
          · fin_cases t <;> simp [pinEmbedding,Ne.symm hb,Ne.symm hq] at ht
        rw [extend_apply' _ _ _ hn]
        simp [frame,pinStore,hq,hb]

theorem pins_normal (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (w tail : Word) (f : Store P)
    (vertex bad rem : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hv : f vertex=HomDigitLabels.Physical.ones n) (hb : f bad=[]) (hr : f rem=[]) :
    ∃ k≤5*n+2+PinPhysical.fuel b h n,
      Executes o (pins vertex bad rem (fun i=>((g i).low,(g i).high)))
        (frame (σ (fun i=>(g i).coordinate) w [] 0
          ((List.ofFn v).flatMap optCode++tail) 0) f) k
        (pinStore n (fun i=>(g i).coordinate) (PinPhysical.results g v w []).1 tail
          (update f bad (PinPhysical.results g v w []).2)) := by
  obtain ⟨k,hk,he⟩ := pins_exec (o:=o) g v w tail f vertex bad rem hvr hbr hv hb hr
  rw [pin_final _ _ _ _ _ _ _ _ _ hbr hr] at he
  exact ⟨k,hk,he⟩

def preparedPins (saved vertex bad rem : P) (symbols : List sig.Symbol)
    (pairs : Fin b → Fin h × Fin h) : Block (Tape b P) :=
  .seq (prepared saved symbols) (pins vertex bad rem pairs)

theorem preparedPins_normal (x : Input sig) (g : Fin b → DifferenceGuess (Fin h) x.vertices)
    (v : Fin x.vertices → Option (Fin h)) (symbols : List sig.Symbol) (tail : Word)
    (f : Store P) (saved vertex bad rem : P) (hvr : vertex≠rem) (hbr : bad≠rem)
    (hs : f saved=x.encode symbols++(List.ofFn v).flatMap optCode++tail)
    (hv : f vertex=HomDigitLabels.Physical.ones x.vertices) (hb : f bad=[]) (hr : f rem=[]) :
    ∃ k≤5*(x.encode symbols++((List.ofFn v).flatMap optCode++tail)).length+2+
      HomDigitLabels.QueryMachine.work g x.rows symbols ((List.ofFn v).flatMap optCode++tail)+
      (5*x.vertices+2+PinPhysical.fuel b h x.vertices),
      Executes o (preparedPins saved vertex bad rem symbols (fun i=>((g i).low,(g i).high)))
        (frame (σ (fun i=>(g i).coordinate) [] [] 0 [] 0) f) k
        (pinStore x.vertices (fun i=>(g i).coordinate)
          (PinPhysical.results g v ((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse []).1 tail
          (update f bad (PinPhysical.results g v ((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse []).2)) := by
  have he := prepared_exec (o:=o) x g symbols [] ((List.ofFn v).flatMap optCode++tail) saved f
    (by simpa only [List.append_assoc] using hs)
  simp only [List.append_nil] at he
  obtain ⟨j,hj,hp⟩ := pins_normal (o:=o) g v
    ((HomDigitLabels.QueryMachine.query g x.rows).encode symbols).reverse tail f vertex bad rem hvr hbr hv hb hr
  exact ⟨_,Nat.add_le_add_left hj _,Executes.seq he hp⟩

def cursor : Tape b P := .inl (.inl (embed .x))

omit [DecidableEq P] in
theorem pinStore_cursor (n : ℕ) (u : Fin b → ℕ) (w tail : Word) (f : Store P) :
    pinStore n u w tail f (cursor (b:=b))=HomDigitLabels.Physical.ones n := rfl

theorem pinStore_cursor_update (n : ℕ) (u : Fin b → ℕ) (w tail : Word) (f : Store P) :
    update (pinStore n u w tail f) cursor []=frame (σ u w [] 0 tail 0) f := by
  funext q
  rcases q with q|q
  · rcases q with q|q
    · rcases q with q|q
      · cases q <;> simp only [cursor,pinStore,frame,join,HomDigitLabels.RowMachine.store,
          HomDigitLabels.Physical.state,embed,update_apply] <;> rfl
      · cases q <;> rfl
    · cases q <;> rfl
  · rw [update_of_ne (show (Sum.inr q : Tape b P)≠cursor by intro e; cases e)]
    rfl

theorem clearCursor_exec (n : ℕ) (u : Fin b → ℕ) (w tail : Word) (f : Store P) :
    Executes o (.erase cursor) (pinStore n u w tail f) (2*n+1)
      (frame (σ u w [] 0 tail 0) f) := by
  have he := erase_exec (o:=o) cursor (HomDigitLabels.Physical.ones n)
    (pinStore n u w tail f) rfl
  simpa only [HomDigitLabels.Physical.ones_length,pinStore_cursor_update] using he

end HomHardness.Blocks.CounterScan.QueryLeaf
#print axioms HomHardness.Blocks.CounterScan.QueryLeaf.pins_exec
