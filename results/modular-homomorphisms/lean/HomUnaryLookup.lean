import HomBlockToken

/-! Physical indexed lookup in a list of unary vertex labels. The dictionary persists
across coordinates. A successful lookup consumes exactly one input token. -/
namespace HomUnaryLookup
open HomHardness HomHardness.Blocks Function

inductive Tape | source | dict | view | index | output | tmp | flag deriving Fintype, DecidableEq
def bits (n : ℕ) : Word := List.replicate n true
def words (xs : List ℕ) : Word := xs.flatMap unary
def st (src dict view : Word) (index : ℕ) (out tmp : Word) : Store Tape
  | .source => src | .dict => dict | .view => view | .index => bits index
  | .output => out | .tmp => tmp | .flag => []

@[simp] theorem src_set (s d v w t z : Word) (i : ℕ) :
    update (st s d v i w t) .source z=st z d v i w t := by funext a; cases a <;> rfl
@[simp] theorem view_set (s d v w t z : Word) (i : ℕ) :
    update (st s d v i w t) .view z=st s d z i w t := by funext a; cases a <;> rfl
@[simp] theorem index_set (s d v w t : Word) (i j : ℕ) :
    update (st s d v i w t) .index (bits j)=st s d v j w t := by funext a; cases a <;> rfl
@[simp] theorem output_set (s d v w t z : Word) (i : ℕ) :
    update (st s d v i w t) .output z=st s d v i z t := by funext a; cases a <;> rfl
@[simp] theorem tmp_set (s d v w t z : Word) (i : ℕ) :
    update (st s d v i w t) .tmp z=st s d v i w z := by funext a; cases a <;> rfl

variable {o : Word → Option ℕ}
def skipEntry : Block Tape := .seq (.token .view .tmp .flag) (.erase .tmp)
def seek : Block Tape := .loop .index .skip skipEntry
def seekFuel (xs : List ℕ) := (xs.map (fun j => 6*j+7)).sum+1

theorem skip_exec (src d tail w : Word) (i j : ℕ) :
    Executes o skipEntry (st src d (unary j++tail) i w []) (6*j+6)
      (st src d tail i w []) := by
  have h := token_exec (o := o) Tape.view Tape.tmp Tape.flag (by decide) (by decide) (by decide)
    j tail (st src d (unary j++tail) i w []) rfl rfl
  change Executes _ _ _ _ (update (update _ Tape.view tail) Tape.tmp (bits j++[])) at h
  rw [List.append_nil,view_set,tmp_set] at h
  have e := erase_exec (o := o) Tape.tmp (bits j) (st src d tail i w (bits j)) rfl
  rw [tmp_set] at e
  have eqn : 4*j+5+(2*(bits j).length+1)=6*j+6 := by simp [bits]; omega
  rw [← eqn]
  exact Executes.seq h e

theorem seek_exec (pre : List ℕ) (tail src d w : Word) :
    Executes o seek (st src d (words pre++tail) pre.length w []) (seekFuel pre)
      (st src d tail 0 w []) := by
  induction pre generalizing tail with
  | nil => simpa [seek,seekFuel,words] using (Executes.done (o := o) (t := Tape.index)
      (a := Block.skip) (b := skipEntry) (s := st src d tail 0 w []) rfl)
  | cons j js ih =>
    have h₁ := skip_exec (o := o) src d (words js++tail) w js.length j
    let s := st src d (words (j::js)++tail) (j::js).length w []
    have hp : s .index=true::bits js.length := by simp [s,st,bits,List.replicate_succ]
    have hstep : Executes o skipEntry (update s Tape.index (bits js.length)) (6*j+6)
        (st src d (words js++tail) js.length w []) := by
      simpa [s,words,List.append_assoc] using h₁
    have h₂ := Executes.loopOne (a := Block.skip) hp hstep (ih tail)
    have eqn : 1+(6*j+6+seekFuel js)=seekFuel (j::js) := by
      simp only [seekFuel,List.map_cons,List.sum_cons]
      omega
    rw [← eqn]
    exact h₂

def lookup : Block Tape :=
  .seq (.copy .dict .view .tmp) (.seq (.token .source .index .flag) (.seq seek
    (.seq (.token .view .output .flag) (.seq (.push .output false) (.erase .view)))))

def lookupFuel (pre : List ℕ) (j : ℕ) (post : List ℕ) :=
  5*(words (pre++j::post)).length+2+
    ((4*pre.length+5)+(seekFuel pre+((4*j+5)+(1+(2*(words post).length+1)))))

theorem lookup_exec (pre : List ℕ) (j : ℕ) (post : List ℕ) (tail w : Word) :
    Executes o lookup (st (unary pre.length++tail) (words (pre++j::post)) [] 0 w [])
      (lookupFuel pre j post)
      (st tail (words (pre++j::post)) [] 0 ((unary j).reverse++w) []) := by
  let d := words (pre++j::post)
  let s := st (unary pre.length++tail) d [] 0 w []
  have h₁ := copy_exec (o := o) Tape.dict Tape.view Tape.tmp (by decide) (by decide) (by decide)
    s rfl
  change Executes _ _ _ (5*d.length+2) (update _ Tape.view (d++[])) at h₁
  rw [List.append_nil] at h₁
  dsimp only [s] at h₁
  rw [view_set] at h₁
  have h₂ := token_exec (o := o) Tape.source Tape.index Tape.flag (by decide) (by decide)
    (by decide) pre.length tail (st (unary pre.length++tail) d d 0 w []) rfl rfl
  change Executes _ _ _ _ (update (update _ Tape.source tail) Tape.index (bits pre.length++[])) at h₂
  rw [List.append_nil,src_set,index_set] at h₂
  have h₃ := seek_exec (o := o) pre (unary j++words post) tail d w
  have hd : words pre++(unary j++words post)=d := by simp [d,words,List.append_assoc]
  rw [hd] at h₃
  have h₄ := token_exec (o := o) Tape.view Tape.output Tape.flag (by decide) (by decide) (by decide)
    j (words post) (st tail d (unary j++words post) 0 w []) rfl rfl
  change Executes _ _ _ _ (update (update _ Tape.view (words post)) Tape.output (bits j++w)) at h₄
  rw [view_set,output_set] at h₄
  have h₅ := Executes.push (o := o) Tape.output false (st tail d (words post) 0 (bits j++w) [])
  change Executes _ _ _ _ (update _ Tape.output (false::(bits j++w))) at h₅
  rw [output_set] at h₅
  have h₆ := erase_exec (o := o) Tape.view (words post) (st tail d (words post) 0 (false::(bits j++w)) []) rfl
  rw [view_set] at h₆
  simpa [lookup,lookupFuel,d,bits,unary] using
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ (Executes.seq h₅ h₆))))

theorem seekFuel_bound (pre : List ℕ) : seekFuel pre≤7*(words pre).length+1 := by
  induction pre with
  | nil => simp [seekFuel,words]
  | cons j js ih =>
    simp only [seekFuel] at ih ⊢
    simp [words,unary] at ih ⊢
    omega

theorem length_le_words (pre : List ℕ) : pre.length≤(words pre).length := by
  induction pre with
  | nil => rfl
  | cons j js ih =>
    simp [words,unary] at ih ⊢
    omega

theorem lookupFuel_bound (pre : List ℕ) (j : ℕ) (post : List ℕ) :
    lookupFuel pre j post≤22*(words (pre++j::post)).length+16 := by
  have hs := seekFuel_bound pre
  have hl := length_le_words pre
  have hd : (words (pre++j::post)).length=(words pre).length+j+1+(words post).length := by
    simp [words,unary,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  unfold lookupFuel
  omega

def indexFuel {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :=
  lookupFuel ((List.ofFn f).take i.val) (f i) ((List.ofFn f).drop (i.val+1))

theorem split_at {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).take i.val ++ (f i)::(List.ofFn f).drop (i.val+1)=List.ofFn f := by
  let xs := List.ofFn f
  have hi : i.val<xs.length := by simp [xs]
  have hv : xs[i.val]=f i := by simp [xs]
  rw [← hv,List.getElem_cons_drop_succ_eq_drop hi,List.take_append_drop]

theorem index_exec {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (tail w : Word) :
    Executes o lookup (st (unary i.val++tail) (words (List.ofFn f)) [] 0 w [])
      (indexFuel f i) (st tail (words (List.ofFn f)) [] 0 ((unary (f i)).reverse++w) []) := by
  have he := lookup_exec (o := o) ((List.ofFn f).take i.val) (f i) ((List.ofFn f).drop (i.val+1)) tail w
  have hl : ((List.ofFn f).take i.val).length=i.val := by simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  rw [hl,split_at] at he
  exact he

theorem index_cost {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    indexFuel f i≤22*(words (List.ofFn f)).length+16 := by
  have he := lookupFuel_bound ((List.ofFn f).take i.val) (f i) ((List.ofFn f).drop (i.val+1))
  rwa [split_at] at he

end HomUnaryLookup

#print axioms HomUnaryLookup.index_exec
#print axioms HomUnaryLookup.index_cost
#print axioms HomUnaryLookup.lookup_exec
#print axioms HomUnaryLookup.lookupFuel_bound
