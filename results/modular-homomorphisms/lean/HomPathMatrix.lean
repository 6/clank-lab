import HomPathAddresses
import HomBlockFrame

namespace HomHardness.Blocks.PathMatrix
open Function PathAddresses
inductive Extra | input | columns | rows | temporary
  deriving DecidableEq, Fintype
abbrev Tape := PathAddresses.Tape ⊕ Extra
abbrev inp : Tape := .inr .input
abbrev cols : Tape := .inr .columns
abbrev rows : Tape := .inr .rows
abbrev tmp : Tape := .inr .temporary
abbrev cnt (c : Counter) : Tape := .inl (.count c)
abbrev output : Tape := .inl .output

def state (v : Counter → ℕ) (bits : Word) (k r : ℕ) (out : Word) : Store Tape
  | .inl t => PathAddresses.state v out t
  | .inr .input => bits
  | .inr .columns => List.replicate k true
  | .inr .rows => List.replicate r true
  | .inr .temporary => []

def emit (n : ℕ) : Block Tape := (tableBlock n (steps n)).reindex Sum.inl
variable {o : Word → Option ℕ}

theorem emit_exec (v : Counter → ℕ) (n : ℕ) (bits : Word) (k r : ℕ) (out : Word) :
    Executes o (emit n) (state v bits k r out) (tableWork v n (steps n))
      (state v bits k r ((steps n).flatMap (rowWord v n) ++ out)) := by
  have h := (table_exec (o := o) v n (steps n) out).reindex
    (Sum.inl : PathAddresses.Tape → Tape) Sum.inl_injective (state v bits k r out)
  have hs : extend (Sum.inl : PathAddresses.Tape → Tape) (PathAddresses.state v out)
      (state v bits k r out) = state v bits k r out :=
    extend_eq_of_frame _ _ _ (by intro t; rfl)
  have ht : extend (Sum.inl : PathAddresses.Tape → Tape)
      (PathAddresses.state v ((steps n).flatMap (rowWord v n) ++ out))
      (state v bits k r out) = state v bits k r ((steps n).flatMap (rowWord v n) ++ out) := by
    funext t
    cases t with
    | inl t => exact Sum.inl_injective.extend_apply _ _ t
    | inr t => cases t <;> simp [extend_apply',state]
  simpa only [emit,hs,ht] using h

def advance (v : Counter → ℕ) (b : Bool) : Counter → ℕ :=
  update (update v Counter.col (v Counter.col+1)) Counter.ordinal
    (v Counter.ordinal + if b then 1 else 0)

def step (n : ℕ) : Block Tape := .branch inp .skip (.push (cnt .col) true)
  (.seq (emit n) (.seq (.push (cnt .ordinal) true) (.push (cnt .col) true)))

def stepWork (v : Counter → ℕ) (n : ℕ) (b : Bool) : ℕ :=
  if b then 1+(tableWork v n (steps n)+2) else 2

def added (v : Counter → ℕ) (n : ℕ) (b : Bool) : Word :=
  if b then (steps n).flatMap (rowWord v n) else []

theorem step_exec (v : Counter → ℕ) (n : ℕ) (b : Bool) (bits : Word) (k r : ℕ) (out : Word) :
    Executes o (step n) (state v (b::bits) k r out) (stepWork v n b)
      (state (advance v b) bits k r (added v n b ++ out)) := by
  have pop : update (state v (b::bits) k r out) inp bits = state v bits k r out := by
    funext t; cases t with
    | inl t => rfl
    | inr t => cases t <;> simp [state]
  cases b with
  | false =>
    have h : Executes o (.push (cnt .col) true) (state v bits k r out) 1
        (state (advance v false) bits k r out) := by
      convert Executes.push (cnt .col) true (state v bits k r out) using 1
      funext t; cases t with
      | inl t => cases t with
        | count c => cases c <;> simp [state,PathAddresses.state,advance,List.replicate_succ]
        | output => rfl
        | scratch => rfl
      | inr t => cases t <;> rfl
    simpa only [step,stepWork,added,Bool.false_eq_true,if_false,List.nil_append] using
      Executes.zero (o := o) (t := inp) (by rfl) (pop ▸ h)
  | true =>
    let s1 := state v bits k r ((steps n).flatMap (rowWord v n) ++ out)
    let s2 := update s1 (cnt .ordinal) (true::s1 (cnt .ordinal))
    let s3 := update s2 (cnt .col) (true::s2 (cnt .col))
    have h := Executes.seq (emit_exec (o := o) v n bits k r out)
      (Executes.seq (Executes.push (cnt .ordinal) true s1) (Executes.push (cnt .col) true s2))
    have hs : s3 = state (advance v true) bits k r ((steps n).flatMap (rowWord v n) ++ out) := by
      funext t; cases t with
      | inl t => cases t with
        | count c => cases c <;> simp [s3,s2,s1,state,PathAddresses.state,advance,List.replicate_succ]
        | output => rfl
        | scratch => rfl
      | inr t => cases t <;> rfl
    change Executes o _ _ _ s3 at h
    rw [hs] at h
    simpa only [step,stepWork,added,if_true] using
      Executes.one (o := o) (t := inp) (by rfl) (pop ▸ h)

def columns (n : ℕ) : Block Tape := .loop cols (step n) (step n)
def finalCounters : Word → (Counter → ℕ) → (Counter → ℕ)
  | [], v => v
  | b::w, v => finalCounters w (advance v b)
def stream (n : ℕ) : Word → (Counter → ℕ) → Word
  | [], _ => []
  | b::w, v => stream n w (advance v b) ++ added v n b

def columnWork (n : ℕ) : Word → (Counter → ℕ) → ℕ
  | [], _ => 1
  | b::w, v => 1+(stepWork v n b + columnWork n w (advance v b))

theorem columns_exec (v : Counter → ℕ) (n : ℕ) (bits tail : Word) (r : ℕ) (out : Word) :
    Executes o (columns n) (state v (bits++tail) bits.length r out) (columnWork n bits v)
      (state (finalCounters bits v) tail 0 r (stream n bits v ++ out)) := by
  induction bits generalizing v out with
  | nil => simpa [columns,columnWork,stream,finalCounters,state] using
      (Executes.done (o := o) (t := cols) (a := step n) (b := step n)
        (s := state v tail 0 r out) (by rfl))
  | cons b bits ih =>
    have pop : update (state v ((b::bits)++tail) (b::bits).length r out) cols
        (List.replicate bits.length true) = state v (b::(bits++tail)) bits.length r out := by
      funext t; cases t with
      | inl t => rfl
      | inr t => cases t <;> simp [state]
    have hs := step_exec (o := o) v n b (bits++tail) bits.length r out
    have hh := Executes.loopOne (o := o) (t := cols) (by simp [state,List.replicate_succ])
      (pop ▸ hs) (ih (advance v b) (added v n b ++ out))
    simpa only [columns,columnWork,stream,finalCounters,List.append_assoc] using hh

theorem final_counters (bits : Word) (v : Counter → ℕ) :
    finalCounters bits v = update (update v Counter.col (v Counter.col+bits.length))
      Counter.ordinal (v Counter.ordinal+bits.count true) := by
  induction bits generalizing v with
  | nil => simp [finalCounters]
  | cons b bits ih =>
    rw [finalCounters,ih]
    funext c; cases c <;> cases b <;>
      simp [advance,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def rowEnd (v : Counter → ℕ) (bits : Word) : Counter → ℕ :=
  update (update (finalCounters bits v) Counter.col 0) Counter.row (v Counter.row+1)

def rowStep (n : ℕ) : Block Tape :=
  .seq (.copy (cnt .right) cols tmp) (.seq (columns n)
    (.seq (.erase (cnt .col)) (.push (cnt .row) true)))

def rowWork (n : ℕ) (bits : Word) (v : Counter → ℕ) : ℕ :=
  (5*v Counter.right+2)+(columnWork n bits v+((2*bits.length+1)+1))

theorem row_exec (v : Counter → ℕ) (n : ℕ) (bits tail : Word) (r : ℕ) (out : Word)
    (hlen : bits.length = v Counter.right) (hc : v Counter.col=0) :
    Executes o (rowStep n) (state v (bits++tail) 0 r out) (rowWork n bits v)
      (state (rowEnd v bits) tail 0 r (stream n bits v ++ out)) := by
  have hcopy : Executes o (.copy (cnt .right) cols tmp) (state v (bits++tail) 0 r out)
      (5*v Counter.right+2) (state v (bits++tail) bits.length r out) := by
    have h := copy_exec (o := o) (cnt .right) cols tmp (by decide) (by decide)
      (by decide) (state v (bits++tail) 0 r out) (by rfl)
    have hs : update (state v (bits++tail) 0 r out) cols
        (state v (bits++tail) 0 r out (cnt .right) ++ state v (bits++tail) 0 r out cols) =
        state v (bits++tail) bits.length r out := by
      funext t; cases t with
      | inl t => rfl
      | inr t => cases t <;> simp [state,PathAddresses.state,hlen]
    rw [hs] at h
    simpa only [state,PathAddresses.state,List.length_replicate] using h
  let vf := finalCounters bits v
  let vf0 := update vf Counter.col 0
  let out' := stream n bits v ++ out
  have he : Executes o (.erase (cnt .col)) (state vf tail 0 r out') (2*bits.length+1)
      (state vf0 tail 0 r out') := by
    have h := erase_exec (o := o) (cnt .col) (List.replicate bits.length true)
      (state vf tail 0 r out') (by simp [state,PathAddresses.state,vf,final_counters,hc])
    have hs : update (state vf tail 0 r out') (cnt .col) [] = state vf0 tail 0 r out' := by
      funext t; cases t with
      | inl t => cases t with
        | count c => cases c <;> simp [state,PathAddresses.state,vf0]
        | output => rfl
        | scratch => rfl
      | inr t => cases t <;> rfl
    rw [hs] at h
    simpa only [List.length_replicate] using h
  have hp : Executes o (.push (cnt .row) true) (state vf0 tail 0 r out') 1
      (state (rowEnd v bits) tail 0 r out') := by
    convert Executes.push (cnt .row) true (state vf0 tail 0 r out') using 1
    funext t; cases t with
    | inl t => cases t with
      | count c => cases c <;> simp [state,PathAddresses.state,vf0,vf,rowEnd,final_counters,List.replicate_succ]
      | output => rfl
      | scratch => rfl
    | inr t => cases t <;> rfl
  exact Executes.seq hcopy (Executes.seq (columns_exec (o := o) v n bits tail r out)
    (Executes.seq he hp))

def grid (n : ℕ) : Block Tape := .loop rows (rowStep n) (rowStep n)
def gridEnd : List Word → (Counter → ℕ) → (Counter → ℕ)
  | [], v => v
  | b::w, v => gridEnd w (rowEnd v b)
def gridStream (n : ℕ) : List Word → (Counter → ℕ) → Word
  | [], _ => []
  | b::w, v => gridStream n w (rowEnd v b) ++ stream n b v

def gridWork (n : ℕ) : List Word → (Counter → ℕ) → ℕ
  | [], _ => 1
  | b::w, v => 1+(rowWork n b v+gridWork n w (rowEnd v b))

theorem grid_exec (v : Counter → ℕ) (n : ℕ) (bs : List Word) (tail : Word) (out : Word)
    (hlen : ∀ b ∈ bs, b.length = v Counter.right) (hc : v Counter.col=0) :
    Executes o (grid n) (state v (bs.flatten++tail) 0 bs.length out) (gridWork n bs v)
      (state (gridEnd bs v) tail 0 0 (gridStream n bs v ++ out)) := by
  induction bs generalizing v out with
  | nil => simpa [grid,gridWork,gridStream,gridEnd,state] using
      (Executes.done (o := o) (t := rows) (a := rowStep n) (b := rowStep n)
        (s := state v tail 0 0 out) (by rfl))
  | cons b bs ih =>
    have pop : update (state v ((b::bs).flatten++tail) 0 (b::bs).length out) rows
        (List.replicate bs.length true) = state v (b++(bs.flatten++tail)) 0 bs.length out := by
      funext t; cases t with
      | inl t => simp [state,List.append_assoc]
      | inr t => cases t <;> simp [state,List.append_assoc]
    have hl : ∀ b' ∈ bs, b'.length = rowEnd v b Counter.right := by
      intro b' hb'
      simpa [rowEnd,final_counters] using hlen b' (by simp [hb'])
    have hz : rowEnd v b Counter.col=0 := by simp [rowEnd]
    have hs := row_exec (o := o) v n b (bs.flatten++tail) bs.length out
      (hlen b (by simp)) hc
    have hh := Executes.loopOne (o := o) (t := rows) (by simp [state,List.replicate_succ])
      (pop ▸ hs) (ih (rowEnd v b) (stream n b v ++ out) hl hz)
    simpa only [grid,gridWork,gridStream,gridEnd,List.append_assoc] using hh

def initial (l r : ℕ) : Counter → ℕ
  | .left => l
  | .right => r
  | .row | .col | .ordinal => 0

def full (n : ℕ) : Block Tape :=
  .seq (.token inp (cnt .left) tmp) (.seq (.token inp (cnt .right) tmp)
    (.seq (.copy (cnt .left) rows tmp) (grid n)))

theorem full_exec (n l r : ℕ) (bs : List Word)
    (hl : bs.length=l) (hr : ∀ b ∈ bs, b.length=r) :
    Executes o (full n) (state (initial 0 0) (unary l++unary r++bs.flatten) 0 0 [])
      ((4*l+5)+((4*r+5)+((5*l+2)+gridWork n bs (initial l r))))
      (state (gridEnd bs (initial l r)) [] 0 0 (gridStream n bs (initial l r))) := by
  have hL : Executes o (.token inp (cnt .left) tmp)
      (state (initial 0 0) (unary l++unary r++bs.flatten) 0 0 []) (4*l+5)
      (state (initial l 0) (unary r++bs.flatten) 0 0 []) := by
    have h := token_exec (o := o) inp (cnt .left) tmp (by decide) (by decide)
      (by decide) l (unary r++bs.flatten)
      (state (initial 0 0) (unary l++unary r++bs.flatten) 0 0 [])
      (by simp [state,List.append_assoc]) (by rfl)
    convert h using 1
    funext t; cases t with
    | inl t => cases t with
      | count c => cases c <;> simp [state,PathAddresses.state,initial]
      | output => rfl
      | scratch => rfl
    | inr t => cases t <;> simp [state]
  have hR : Executes o (.token inp (cnt .right) tmp)
      (state (initial l 0) (unary r++bs.flatten) 0 0 []) (4*r+5)
      (state (initial l r) bs.flatten 0 0 []) := by
    have h := token_exec (o := o) inp (cnt .right) tmp (by decide) (by decide)
      (by decide) r bs.flatten (state (initial l 0) (unary r++bs.flatten) 0 0 [])
      (by rfl) (by rfl)
    convert h using 1
    funext t; cases t with
    | inl t => cases t with
      | count c => cases c <;> simp [state,PathAddresses.state,initial]
      | output => rfl
      | scratch => rfl
    | inr t => cases t <;> simp [state]
  have hC : Executes o (.copy (cnt .left) rows tmp) (state (initial l r) bs.flatten 0 0 [])
      (5*l+2) (state (initial l r) bs.flatten 0 l []) := by
    have h := copy_exec (o := o) (cnt .left) rows tmp (by decide) (by decide)
      (by decide) (state (initial l r) bs.flatten 0 0 []) (by rfl)
    have hs : update (state (initial l r) bs.flatten 0 0 []) rows
        (state (initial l r) bs.flatten 0 0 [] (cnt .left) ++
         state (initial l r) bs.flatten 0 0 [] rows) = state (initial l r) bs.flatten 0 l [] := by
      funext t; cases t with
      | inl t => rfl
      | inr t => cases t <;> simp [state,PathAddresses.state,initial]
    rw [hs] at h
    simpa only [state,PathAddresses.state,initial,List.length_replicate] using h
  have hG := grid_exec (o := o) (initial l r) n bs [] [] (by simpa only [initial] using hr) (by rfl)
  simp only [List.append_nil,hl] at hG
  exact Executes.seq hL (Executes.seq hR (Executes.seq hC hG))

open BipartiteInput

def matrixRows (g : BipartiteInput) : List Word :=
  List.ofFn (fun i : Fin g.left => List.ofFn (fun j : Fin g.right => g.edge i j))
noncomputable def machine (n : ℕ) := (full n).machine inp output

theorem machine_exec (n : ℕ) (g : BipartiteInput) :
    (machine n).execute o
      (((4*g.left+5)+((4*g.right+5)+((5*g.left+2)+
        gridWork n (matrixRows g) (initial g.left g.right))))+1) g.encode =
      some (gridStream n (matrixRows g) (initial g.left g.right)) := by
  have h := full_exec (o := o) n g.left g.right (matrixRows g)
    (by simp [matrixRows]) (by
      intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      simp)
  have hs : state (initial 0 0) (unary g.left++unary g.right++(matrixRows g).flatten) 0 0 [] =
      update (fun _ : Tape => []) inp g.encode := by
    funext t; cases t with
    | inl t => cases t with
      | count c => cases c <;> simp [state,PathAddresses.state,initial]
      | output => rfl
      | scratch => rfl
    | inr t => cases t <;> simp [state,matrixRows,BipartiteInput.encode]
  rw [hs] at h
  exact h.machine

def unit (n M : ℕ) : ℕ := 5+2*(n+1)*(5*(n+4)*M+3*n+12)

theorem column_work_fixed (v : Counter → ℕ) (n : ℕ) (bits : Word) (M : ℕ)
    (hv : ∀ c, v c+bits.length ≤ M) :
    columnWork n bits v ≤ 1+bits.length*unit n M := by
  induction bits generalizing v with
  | nil => simp [columnWork]
  | cons b bits ih =>
    have ht : ∀ c, advance v b c+bits.length ≤ M := by
      intro c
      have hc := hv c
      cases c <;> cases b <;> simp [advance] <;> simp only [List.length_cons] at hc <;> omega
    have htail := ih (advance v b) ht
    have hs := path_table_work_bound v n M (fun c => by have := hv c; omega)
    cases b <;> simp only [columnWork,stepWork,if_true,Bool.false_eq_true,if_false,List.length_cons]
    · have hu : 3 ≤ unit n M := by unfold unit; omega
      nlinarith
    · unfold unit at *
      nlinarith

def mass (bs : List Word) : ℕ := (bs.map List.length).sum

theorem grid_work_fixed (v : Counter → ℕ) (n : ℕ) (bs : List Word) (M : ℕ)
    (hv : ∀ c, v c+mass bs+bs.length ≤ M) :
    gridWork n bs v ≤ 1+bs.length*(5*M+6)+mass bs*(unit n M+2) := by
  induction bs generalizing v with
  | nil => simp [gridWork,mass]
  | cons b bs ih =>
    have ht : ∀ c, rowEnd v b c+mass bs+bs.length ≤ M := by
      intro c
      have hc := hv c
      have hb : b.count true ≤ b.length := List.count_le_length
      simp only [mass] at *
      cases c <;> simp [rowEnd,final_counters] <;>
        simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at hc <;> omega
    have htail := ih (rowEnd v b) ht
    have hs := column_work_fixed v n b M (fun c => by have hc := hv c; simp [mass] at hc; omega)
    have hr := hv Counter.right
    have hm : v Counter.right ≤ M := by omega
    simp only [gridWork,rowWork,mass,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

theorem matrix_mass (g : BipartiteInput) : mass (matrixRows g) = g.left*g.right := by
  simp [mass,matrixRows,List.map_ofFn,List.sum_ofFn]

@[simp] theorem matrix_rows_length (g : BipartiteInput) : (matrixRows g).length=g.left := by
  simp [matrixRows]

theorem machine_work_bound (n : ℕ) (g : BipartiteInput) :
    ((4*g.left+5)+((4*g.right+5)+((5*g.left+2)+
      gridWork n (matrixRows g) (initial g.left g.right))))+1 ≤
      14+g.encode.length*(5*(2*(g.encode.length+1))+21+unit n (2*(g.encode.length+1))) := by
  let E := g.encode.length
  let M := 2*(E+1)
  have he : E=g.left+g.right+2+g.left*g.right := by simpa only [EdgeStream.matrix_length] using EdgeStream.encoded_length g
  have hL : g.left ≤ E := by omega
  have hR : g.right ≤ E := by omega
  have hB : g.left*g.right ≤ E := by omega
  have h := grid_work_fixed (initial g.left g.right) n (matrixRows g) M (by
    intro c
    cases c <;> simp only [initial,matrix_mass,matrix_rows_length,M] <;> omega)
  simp only [matrix_mass,matrix_rows_length] at h
  have h1 := Nat.mul_le_mul_right (5*M+6) hL
  have h2 := Nat.mul_le_mul_right (unit n M+2) hB
  change _ ≤ 14+E*(5*M+21+unit n M)
  nlinarith

#print axioms machine_work_bound
#print axioms machine_exec
#print axioms grid_exec
#print axioms row_exec
#print axioms emit_exec
#print axioms step_exec
#print axioms columns_exec
end HomHardness.Blocks.PathMatrix
