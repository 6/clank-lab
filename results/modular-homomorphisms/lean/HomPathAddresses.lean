import HomEdgeOrdinals

namespace HomHardness.Blocks.PathAddresses
open Function
inductive Counter | left | right | row | col | ordinal
  deriving DecidableEq, Fintype
inductive Tape | count (c : Counter) | output | scratch
  deriving DecidableEq, Fintype
open Tape

def state (v : Counter → ℕ) (out : Word) : Store Tape
  | count c => List.replicate (v c) true
  | output => out
  | scratch => []

def copies : List Counter → Block Tape
  | [] => .skip
  | c::cs => .seq (.copy (count c) output scratch) (copies cs)
def value (v : Counter → ℕ) (cs : List Counter) : ℕ := (cs.map v).sum
variable {o : Word → Option ℕ}

theorem copies_exec (v : Counter → ℕ) (cs : List Counter) (out : Word) :
    Executes o (copies cs) (state v out) (5*value v cs+2*cs.length+1)
      (state v (List.replicate (value v cs) true ++ out)) := by
  induction cs generalizing out with
  | nil => simpa [copies,value,state] using Executes.skip (o := o) (state v out)
  | cons c cs ih =>
    have hc : Executes o (.copy (count c) output scratch) (state v out) (5*v c+2)
        (state v (List.replicate (v c) true ++ out)) := by
      have h := copy_exec (o := o) (count c) output scratch (by intro h; cases h) (by intro h; cases h)
        (by decide) (state v out) (by rfl)
      have hs : update (state v out) output (state v out (count c) ++ state v out output) =
          state v (List.replicate (v c) true ++ out) := by
        funext t; cases t <;> simp [state]
      rw [hs] at h
      simpa only [state,List.length_replicate] using h
    have h := Executes.seq hc (ih (List.replicate (v c) true ++ out))
    have hs : state v (List.replicate (value v cs) true ++ (List.replicate (v c) true ++ out)) =
        state v (List.replicate (value v (c::cs)) true ++ out) := by
      simp only [value,List.map_cons,List.sum_cons]
      rw [Nat.add_comm (v c),List.replicate_add,List.append_assoc]
    rw [hs] at h
    convert h using 1; simp only [copies,value,List.map_cons,List.sum_cons,List.length_cons]; omega

def address (cs : List Counter) (t : ℕ) : Block Tape :=
  .seq (.push output false) (.seq (copies cs) (.literal output (List.replicate t true)))

theorem address_exec (v : Counter → ℕ) (cs : List Counter) (t : ℕ) (out : Word) :
    Executes o (address cs t) (state v out) (5*value v cs+2*cs.length+t+3)
      (state v (unary (value v cs+t) ++ out)) := by
  have hp : Executes o (.push output false) (state v out) 1 (state v (false::out)) := by
    convert Executes.push output false (state v out) using 1
    funext x; cases x <;> rfl
  have hl : Executes o (.literal output (List.replicate t true))
      (state v (List.replicate (value v cs) true ++ false::out)) (t+1)
      (state v (List.replicate t true ++ List.replicate (value v cs) true ++ false::out)) := by
    have h := literal_exec (o := o) (state v (List.replicate (value v cs) true ++ false::out))
      output (List.replicate t true)
    have hs : update (state v (List.replicate (value v cs) true ++ false::out)) output
        (List.replicate t true ++ state v (List.replicate (value v cs) true ++ false::out) output) =
        state v (List.replicate t true ++ List.replicate (value v cs) true ++ false::out) := by
      funext x; cases x <;> simp [state,← List.append_assoc]
    simpa only [List.length_replicate,hs] using h
  have h := Executes.seq hp (Executes.seq (copies_exec v cs (false::out)) hl)
  have hs : state v (List.replicate t true ++ List.replicate (value v cs) true ++ false::out) =
      state v (unary (value v cs+t) ++ out) := by
    simp only [unary,Nat.add_comm (value v cs) t,List.replicate_add,List.append_assoc,List.cons_append,List.nil_append]
  rw [hs] at h
  convert h using 1; omega

open Counter

def endpointTerms (n j : ℕ) : List Counter :=
  if j = 0 then [row] else if j = n+1 then [left,col]
  else [left,right,left,right] ++ List.replicate n ordinal

def endpointTail (n j : ℕ) : ℕ := if j = 0 ∨ j = n+1 then 0 else j-1

def endpoint (n j : ℕ) : Block Tape := address (endpointTerms n j) (endpointTail n j)
def endpointValue (v : Counter → ℕ) (n j : ℕ) : ℕ :=
  if j = 0 then v row else if j = n+1 then v left+v col
  else 2*(v left+v right)+n*v ordinal+(j-1)

theorem endpoint_value (v : Counter → ℕ) (n j : ℕ) :
    value v (endpointTerms n j)+endpointTail n j = endpointValue v n j := by
  by_cases h0 : j=0
  · simp [endpointTerms,endpointTail,endpointValue,h0,value]
  · by_cases hn : j=n+1
    · simp [endpointTerms,endpointTail,endpointValue,h0,hn,value]
    · simp [endpointTerms,endpointTail,endpointValue,h0,hn,value,List.sum_replicate]; omega

theorem endpoint_exec (v : Counter → ℕ) (n j : ℕ) (out : Word) :
    Executes o (endpoint n j) (state v out)
      (5*value v (endpointTerms n j)+2*(endpointTerms n j).length+endpointTail n j+3)
      (state v (unary (endpointValue v n j) ++ out)) := by
  simpa only [endpoint,endpoint_value] using address_exec (o := o) v (endpointTerms n j) (endpointTail n j) out

open BipartiteInput GeneralPathEncoding HomPathQueries

def counters (g : BipartiteInput) (e : Fin (edges g).length) : Counter → ℕ
  | Counter.left => g.left
  | Counter.right => g.right
  | Counter.row => (edgeEquiv g e).val.1.val
  | Counter.col => (edgeEquiv g e).val.2.val
  | Counter.ordinal => e.val

theorem endpoint_is_code (g : BipartiteInput) (n : ℕ) (e : Fin (edges g).length)
    (j : Fin (n+2)) :
    endpointValue (counters g e) n j.val =
      (code g n (pathVertex g.edgeSet n (edgeEquiv g e) j)).val := by
  unfold endpointValue pathVertex
  split_ifs with h0 hn
  · simp [root,code,counters,finSumFinEquiv]
  · simp [root,code,counters,finSumFinEquiv]
  · simp [inner,code,counters,finSumFinEquiv,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
    omega

def endpointWork (v : Counter → ℕ) (n j : ℕ) : ℕ :=
  5*value v (endpointTerms n j)+2*(endpointTerms n j).length+endpointTail n j+3

def rowBlock (n : ℕ) (ij : ℕ × ℕ) : Block Tape :=
  .seq (endpoint n ij.2) (endpoint n ij.1)
def rowWord (v : Counter → ℕ) (n : ℕ) (ij : ℕ × ℕ) : Word :=
  unary (endpointValue v n ij.1) ++ unary (endpointValue v n ij.2)
def rowWork (v : Counter → ℕ) (n : ℕ) (ij : ℕ × ℕ) : ℕ :=
  endpointWork v n ij.2 + endpointWork v n ij.1

theorem row_exec (v : Counter → ℕ) (n : ℕ) (ij : ℕ × ℕ) (out : Word) :
    Executes o (rowBlock n ij) (state v out) (rowWork v n ij)
      (state v (rowWord v n ij ++ out)) := by
  simpa only [rowBlock,rowWork,rowWord,endpointWork,List.append_assoc] using
    Executes.seq (endpoint_exec (o := o) v n ij.2 out)
      (endpoint_exec (o := o) v n ij.1 (unary (endpointValue v n ij.2) ++ out))

def tableBlock (n : ℕ) : List (ℕ × ℕ) → Block Tape
  | [] => .skip
  | ij::ijs => .seq (tableBlock n ijs) (rowBlock n ij)
def tableWork (v : Counter → ℕ) (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | ij::ijs => tableWork v n ijs + rowWork v n ij

theorem table_exec (v : Counter → ℕ) (n : ℕ) (ijs : List (ℕ × ℕ)) (out : Word) :
    Executes o (tableBlock n ijs) (state v out) (tableWork v n ijs)
      (state v (ijs.flatMap (rowWord v n) ++ out)) := by
  induction ijs generalizing out with
  | nil => simpa [tableBlock,tableWork] using Executes.skip (o := o) (state v out)
  | cons ij ijs ih =>
    simpa only [tableBlock,tableWork,List.flatMap_cons,List.append_assoc] using
      Executes.seq (ih out) (row_exec (o := o) v n ij (ijs.flatMap (rowWord v n) ++ out))

def steps (n : ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun i : Fin (n+1) => (i.val,i.val+1))

theorem edge_table_word (g : BipartiteInput) (n : ℕ) (e : Fin (edges g).length) :
    (steps n).flatMap (rowWord (counters g e) n) =
      (List.ofFn (fun i : Fin (n+1) =>
        unary (code g n (pathVertex g.edgeSet n (edgeEquiv g e) i.castSucc)).val ++
        unary (code g n (pathVertex g.edgeSet n (edgeEquiv g e) i.succ)).val)).flatten := by
  simp only [steps,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [rowWord]
  change unary (endpointValue (counters g e) n i.castSucc.val) ++
    unary (endpointValue (counters g e) n i.succ.val) = _
  rw [endpoint_is_code g n e i.castSucc,endpoint_is_code g n e i.succ]

theorem value_bound (v : Counter → ℕ) (cs : List Counter) (M : ℕ)
    (hv : ∀ c, v c ≤ M) : value v cs ≤ cs.length*M := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    simp only [value,List.map_cons,List.sum_cons,List.length_cons]
    have hc := hv c
    change value v cs ≤ cs.length*M at ih
    change v c + value v cs ≤ (cs.length+1)*M
    nlinarith

theorem endpoint_work_bound (v : Counter → ℕ) (n j M : ℕ)
    (hv : ∀ c, v c ≤ M) (hj : j ≤ n+1) :
    endpointWork v n j ≤ 5*(n+4)*M+3*n+12 := by
  have hl : (endpointTerms n j).length ≤ n+4 := by
    unfold endpointTerms
    split_ifs <;> simp
  have ht : endpointTail n j ≤ n+1 := by
    unfold endpointTail
    split_ifs <;> omega
  have hx := value_bound v (endpointTerms n j) M hv
  unfold endpointWork
  have hm : (endpointTerms n j).length*M ≤ (n+4)*M := Nat.mul_le_mul_right M hl
  nlinarith

theorem table_work_bound (v : Counter → ℕ) (n : ℕ) (ijs : List (ℕ × ℕ)) (C : ℕ)
    (hC : ∀ ij ∈ ijs, rowWork v n ij ≤ C) :
    tableWork v n ijs ≤ 1+ijs.length*C := by
  induction ijs with
  | nil => simp [tableWork]
  | cons ij ijs ih =>
    have hx := hC ij (by simp)
    have ht := ih (fun ij hij => hC ij (by simp [hij]))
    simp only [tableWork,List.length_cons]
    nlinarith

theorem path_table_work_bound (v : Counter → ℕ) (n M : ℕ) (hv : ∀ c, v c ≤ M) :
    tableWork v n (steps n) ≤ 1+(n+1)*(2*(5*(n+4)*M+3*n+12)) := by
  have h := table_work_bound v n (steps n) (2*(5*(n+4)*M+3*n+12)) (by
    intro ij hij
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hij
    have h1 := endpoint_work_bound v n i.val M hv (by omega)
    have h2 := endpoint_work_bound v n (i.val+1) M hv (by omega)
    unfold rowWork
    dsimp
    omega)
  simpa only [steps,List.length_ofFn] using h

#print axioms path_table_work_bound
#print axioms table_exec
#print axioms edge_table_word
#print axioms copies_exec
#print axioms endpoint_exec
#print axioms endpoint_is_code
end HomHardness.Blocks.PathAddresses
