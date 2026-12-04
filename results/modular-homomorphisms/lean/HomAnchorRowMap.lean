import HomUnaryLookup
import HomDigitRowMachine

/-! Renumber the variable rows of an anchor table with a persistent physical dictionary. -/
namespace HomAnchorRowMap
open HomHardness HomHardness.Blocks Function
open HomUnaryLookup (Tape st bits words indexFuel)
open HomDigitLabels.RowMachine (copiesOf)

abbrev Bank := Tape ⊕ Unit
abbrev src : Bank := .inl .source
abbrev out : Bank := .inl .output
abbrev tmp : Bank := .inl .tmp
abbrev flag : Bank := .inl .flag
abbrev cnt : Bank := .inr ()
def join (v : Store Tape) (r : ℕ) : Store Bank := Sum.elim v (fun _ => bits r)
abbrev state (D s w : Word) (r : ℕ) := join (st s D [] 0 w []) r

theorem ext_join (v old : Store Tape) (r : ℕ) :
    extend (.inl : Tape → Bank) v (join old r)=join v r := by
  funext j
  cases j with
  | inl j => exact Sum.inl_injective.extend_apply _ _ j
  | inr j =>
    have hn : ¬∃ i : Tape,Sum.inl i=(Sum.inr j : Bank) := by simp
    rw [extend_apply' _ _ _ hn]
    rfl

theorem lift_exec {o : Word → Option ℕ} {P : Block Tape} {v v' : Store Tape} {k : ℕ}
    (h : Executes o P v k v') (r : ℕ) :
    Executes o (P.reindex Sum.inl) (join v r) k (join v' r) := by
  simpa only [ext_join] using h.reindex Sum.inl Sum.inl_injective (join v r)

theorem upd_src (D s w x : Word) (r : ℕ) :
    update (state D s w r) src x=state D x w r := by
  funext j; rcases j with j|j <;> cases j <;> rfl
theorem upd_out (D s w x : Word) (r : ℕ) :
    update (state D s w r) out x=state D s x r := by
  funext j; rcases j with j|j <;> cases j <;> rfl
theorem upd_cnt (D s w : Word) (r k : ℕ) :
    update (state D s w r) cnt (bits k)=state D s w k := by
  funext j; rcases j with j|j <;> cases j <;> rfl

variable {n : ℕ} {o : Word → Option ℕ}
def rowWord (g : Fin n → ℕ) (xs : List (Fin n)) := xs.flatMap (fun i => unary (g i))
def dict (f : Fin n → ℕ) := words (List.ofFn f)
def one : Block Bank := HomUnaryLookup.lookup.reindex Sum.inl
def row (a : ℕ) := copiesOf one a
def rowFuel (f : Fin n → ℕ) (xs : List (Fin n)) := (xs.map (indexFuel f)).sum+1

theorem row_exec (f : Fin n → ℕ) (xs : List (Fin n)) (tail w : Word) (r : ℕ) :
    Executes o (row xs.length) (state (dict f) (rowWord Fin.val xs++tail) w r)
      (rowFuel f xs) (state (dict f) tail ((rowWord f xs).reverse++w) r) := by
  induction xs generalizing w with
  | nil => simpa [row,copiesOf,rowWord,rowFuel] using
      (Executes.skip (o := o) (state (dict f) tail w r))
  | cons i xs ih =>
    have h₁ := lift_exec (HomUnaryLookup.index_exec (o := o) f i (rowWord Fin.val xs++tail) w) r
    have h₂ := ih ((unary (f i)).reverse++w)
    simpa [row,one,copiesOf,rowWord,rowFuel,dict,List.append_assoc,Nat.add_assoc] using
      Executes.seq h₁ h₂

theorem row_cost (f : Fin n → ℕ) (xs : List (Fin n)) :
    rowFuel f xs ≤ xs.length*(22*(dict f).length+16)+1 := by
  induction xs with
  | nil => simp [rowFuel]
  | cons i xs ih =>
    have he := HomUnaryLookup.index_cost f i
    change _ ≤ 22*(dict f).length+16 at he
    simp only [rowFuel,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

def payload (a : ℕ) : Block Bank := .loop cnt .skip (row a)
def dataWord (g : Fin n → ℕ) (rows : List (List (Fin n))) := rows.flatMap (rowWord g)
def payloadFuel (f : Fin n → ℕ) (rows : List (List (Fin n))) :=
  (rows.map fun xs => 1+rowFuel f xs).sum+1

theorem payload_exec (a : ℕ) (f : Fin n → ℕ) (rows : List (List (Fin n)))
    (ha : ∀ xs∈rows,xs.length=a) (tail w : Word) :
    Executes o (payload a) (state (dict f) (dataWord Fin.val rows++tail) w rows.length)
      (payloadFuel f rows) (state (dict f) tail ((dataWord f rows).reverse++w) 0) := by
  induction rows generalizing w with
  | nil => simpa [payload,payloadFuel,dataWord] using (Executes.done (o := o)
      (a := Block.skip) (b := row a) (s := state (dict f) tail w 0) (t := cnt) rfl)
  | cons xs rows ih =>
    let s := state (dict f) (dataWord Fin.val (xs::rows)++tail) w (xs::rows).length
    have hs : s cnt=true::bits rows.length := by simp [s,join,bits,List.replicate_succ]
    have h₁ := row_exec (o := o) f xs (dataWord Fin.val rows++tail) w rows.length
    rw [ha xs (by simp)] at h₁
    have hstep : Executes o (row a) (update s cnt (bits rows.length)) (rowFuel f xs)
        (state (dict f) (dataWord Fin.val rows++tail) ((rowWord f xs).reverse++w) rows.length) := by
      simpa only [s,upd_cnt,dataWord,List.flatMap_cons,List.append_assoc] using h₁
    have h₂ := ih (fun y hy => ha y (by simp [hy])) ((rowWord f xs).reverse++w)
    simpa [payload,s,dataWord,payloadFuel,Nat.add_assoc,List.append_assoc] using
      Executes.loopOne (a := Block.skip) hs hstep h₂

theorem payload_cost (a : ℕ) (f : Fin n → ℕ) (rows : List (List (Fin n)))
    (ha : ∀ xs∈rows,xs.length=a) :
    payloadFuel f rows ≤ rows.length*(a*(22*(dict f).length+16)+2)+1 := by
  induction rows with
  | nil => simp [payloadFuel]
  | cons xs rows ih =>
    have he := row_cost f xs
    rw [ha xs (by simp)] at he
    have hi := ih (fun y hy => ha y (by simp [hy]))
    simp only [payloadFuel,List.map_cons,List.sum_cons,List.length_cons] at hi ⊢
    rw [Nat.succ_mul]
    omega

end HomAnchorRowMap

#print axioms HomAnchorRowMap.row_exec
#print axioms HomAnchorRowMap.payload_exec
#print axioms HomAnchorRowMap.payload_cost
