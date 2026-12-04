import HomBlockToken
import HomGeneralPathEncoding

namespace HomHardness.Blocks.EdgeStream
open Function

inductive Tape | input | position | ordinal | output | scratch | left | right | flag
  deriving DecidableEq, Fintype
open Tape

def state (bits : Word) (k q : ℕ) (out l r : Word) : Store Tape
  | input => bits
  | position => List.replicate k true
  | ordinal => List.replicate q true
  | output => out
  | left => l
  | right => r
  | scratch | flag => []

def emit : Block Tape :=
  .seq (.push output false) (.seq (.copy position output scratch)
    (.seq (.push output false) (.seq (.copy ordinal output scratch)
      (.seq (.push position true) (.push ordinal true)))))

def scan : Block Tape := .loop input (.push position true) emit

variable {o : Word → Option ℕ}

theorem emit_exec (bits : Word) (k q : ℕ) (out l r : Word) :
    Executes o emit (state bits k q out l r) (5*(k+q)+8)
      (state bits (k+1) (q+1) (unary q ++ unary k ++ out) l r) := by
  let s := state bits k q out l r
  let s1 := update s output (false :: out)
  let s2 := update s1 output (List.replicate k true ++ s1 output)
  let s3 := update s2 output (false :: s2 output)
  let s4 := update s3 output (List.replicate q true ++ s3 output)
  let s5 := update s4 position (true :: s4 position)
  let s6 := update s5 ordinal (true :: s5 ordinal)
  have h1 : Executes o (.push output false) s 1 s1 := Executes.push _ _ _
  have h2 : Executes o (.copy position output scratch) s1 (5*k+2) s2 := by
    simpa [s2,s1,s,state] using copy_exec (o := o) position output scratch
      (by decide) (by decide) (by decide) s1 (by simp [s1,s,state])
  have h3 : Executes o (.push output false) s2 1 s3 := Executes.push _ _ _
  have h4 : Executes o (.copy ordinal output scratch) s3 (5*q+2) s4 := by
    simpa [s4,s3,s2,s1,s,state] using copy_exec (o := o) ordinal output scratch
      (by decide) (by decide) (by decide) s3 (by simp [s3,s2,s1,s,state])
  have h5 : Executes o (.push position true) s4 1 s5 := Executes.push _ _ _
  have h6 : Executes o (.push ordinal true) s5 1 s6 := Executes.push _ _ _
  have hh := Executes.seq h1 (Executes.seq h2 (Executes.seq h3
    (Executes.seq h4 (Executes.seq h5 h6))))
  have hf : s6 = state bits (k+1) (q+1) (unary q ++ unary k ++ out) l r := by
    funext t
    cases t <;> simp [s6,s5,s4,s3,s2,s1,s,state,unary,List.replicate_succ,List.append_assoc]
  rw [hf] at hh
  convert hh using 1; first | rfl | omega

def stream : Word → ℕ → ℕ → Word
  | [], _, _ => []
  | false :: w, k, q => stream w (k+1) q
  | true :: w, k, q => stream w (k+1) (q+1) ++ unary q ++ unary k

def work : Word → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | false :: w, k, q => 2 + work w (k+1) q
  | true :: w, k, q => 5*(k+q)+9 + work w (k+1) (q+1)

theorem scan_exec (bits : Word) (k q : ℕ) (out l r : Word) :
    Executes o scan (state bits k q out l r) (work bits k q)
      (state [] (k+bits.length) (q+bits.count true) (stream bits k q ++ out) l r) := by
  induction bits generalizing k q out with
  | nil => simpa [scan,state,work,stream] using
      (Executes.done (o := o) (t := input) (a := .push position true) (b := emit)
        (s := state [] k q out l r) (by rfl))
  | cons b w ih =>
    have pop : update (state (b::w) k q out l r) input w = state w k q out l r := by
      funext t; cases t <;> simp [state]
    cases b with
    | false =>
      have step : Executes o (.push position true) (state w k q out l r) 1
          (state w (k+1) q out l r) := by
        convert Executes.push position true (state w k q out l r) using 1
        funext t; cases t <;> simp [state,List.replicate_succ]
      have hh := Executes.loopZero (o := o) (t := input) (by rfl)
        (pop ▸ step) (ih (k+1) q out)
      convert hh using 1 <;> simp [scan,work,stream,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega
    | true =>
      have hh := Executes.loopOne (o := o) (t := input) (by rfl)
        (pop ▸ emit_exec w k q out l r) (ih (k+1) (q+1) (unary q ++ unary k ++ out))
      convert hh using 1 <;> simp [scan,work,stream,List.count_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega

theorem work_bound (bits : Word) (k q : ℕ) :
    work bits k q ≤ 1 + bits.length * (5*(k+q)+10*bits.length+9) := by
  induction bits generalizing k q with
  | nil => simp [work]
  | cons b w ih =>
    cases b with
    | false => have h := ih (k+1) q; simp only [work,List.length_cons]; nlinarith
    | true => have h := ih (k+1) (q+1); simp only [work,List.length_cons]; nlinarith

theorem stream_length_bound (bits : Word) (k q : ℕ) :
    (stream bits k q).length ≤ bits.length * (k+q+2*bits.length+2) := by
  induction bits generalizing k q with
  | nil => simp [stream]
  | cons b w ih =>
    cases b with
    | false => have h := ih (k+1) q; simp only [stream,List.length_cons]; nlinarith
    | true =>
      have h := ih (k+1) (q+1)
      simp only [stream,List.length_cons,List.length_append,unary,List.length_replicate,List.length_singleton,List.length_nil]
      nlinarith

def full : Block Tape :=
  .seq (.token input left flag) (.seq (.token input right flag) scan)

theorem full_exec (bits : Word) (l r : ℕ) :
    Executes o full (state (unary l ++ unary r ++ bits) 0 0 [] [] [])
      ((4*l+5)+((4*r+5)+work bits 0 0))
      (state [] bits.length (bits.count true) (stream bits 0 0)
        (List.replicate l true) (List.replicate r true)) := by
  have hl : Executes o (.token input left flag)
      (state (unary l ++ unary r ++ bits) 0 0 [] [] []) (4*l+5)
      (state (unary r ++ bits) 0 0 [] (List.replicate l true) []) := by
    convert token_exec (o := o) input left flag (by decide) (by decide) (by decide)
      l (unary r ++ bits) (state (unary l ++ unary r ++ bits) 0 0 [] [] [])
      (by simp [state,List.append_assoc]) (by rfl) using 1
    funext t; cases t <;> simp [state]
  have hr : Executes o (.token input right flag)
      (state (unary r ++ bits) 0 0 [] (List.replicate l true) []) (4*r+5)
      (state bits 0 0 [] (List.replicate l true) (List.replicate r true)) := by
    convert token_exec (o := o) input right flag (by decide) (by decide) (by decide)
      r bits (state (unary r ++ bits) 0 0 [] (List.replicate l true) [])
      (by rfl) (by rfl) using 1
    funext t; cases t <;> simp [state]
  simpa [full] using Executes.seq hl (Executes.seq hr
    (scan_exec bits 0 0 [] (List.replicate l true) (List.replicate r true)))

def entries : Word → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | false :: w, k, q => entries w (k+1) q
  | true :: w, k, q => entries w (k+1) (q+1) ++ [(q,k)]

theorem stream_entries (bits : Word) (k q : ℕ) :
    stream bits k q = (entries bits k q).flatMap (fun e => unary e.1 ++ unary e.2) := by
  induction bits generalizing k q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [stream,entries,ih,List.flatMap_append,List.append_assoc]

theorem entries_ordinals (bits : Word) (k q : ℕ) :
    (entries bits k q).map Prod.fst = (List.range' q (bits.count true)).reverse := by
  induction bits generalizing k q with
  | nil => simp [entries]
  | cons b w ih => cases b <;> simp [entries,List.count_cons,ih,List.range'_succ,List.reverse_cons]

theorem entries_length (bits : Word) (k q : ℕ) :
    (entries bits k q).length = bits.count true := by
  have h := congrArg List.length (entries_ordinals bits k q)
  simpa using h

theorem entries_positions (bits : Word) (k q p : ℕ) :
    p ∈ (entries bits k q).map Prod.snd ↔ ∃ i, bits[i]? = some true ∧ p = k+i := by
  induction bits generalizing k q p with
  | nil => simp [entries]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [entries,ih]
      constructor
      · rintro ⟨i,hi,hp⟩
        exact ⟨i+1,by simpa using hi,by omega⟩
      · rintro ⟨i,hi,hp⟩
        cases i with
        | zero => simp at hi
        | succ i => exact ⟨i,by simpa using hi,by omega⟩
    | true =>
      simp only [entries,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,ih]
      constructor
      · rintro (⟨i,hi,hp⟩ | hp)
        · exact ⟨i+1,by simpa using hi,by omega⟩
        · exact ⟨0,by simp,by omega⟩
      · rintro ⟨i,hi,hp⟩
        cases i with
        | zero => exact Or.inr (by omega)
        | succ i => exact Or.inl ⟨i,by simpa using hi,by omega⟩

def matrix (g : BipartiteInput) : Word :=
  (List.ofFn fun i : Fin g.left => List.ofFn fun j : Fin g.right => g.edge i j).flatten

theorem matrix_length (g : BipartiteInput) : (matrix g).length = g.left*g.right := by
  simp [matrix,List.length_flatten,List.sum_ofFn]

theorem matrix_eq_ofFn (g : BipartiteInput) : matrix g = List.ofFn
    (fun x : Fin (g.left*g.right) => g.edge (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) := by
  rw [List.ofFn_mul]
  unfold matrix
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he : finProdFinEquiv (i,j) = (⟨i.val*g.right+j.val,by nlinarith [i.isLt,j.isLt]⟩ : Fin (g.left*g.right)) := by
    ext; simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [← he]
  simp

theorem matrix_get (g : BipartiteInput) (i : Fin g.left) (j : Fin g.right) :
    (matrix g)[i.val*g.right+j.val]? = some (g.edge i j) := by
  have he : (finProdFinEquiv (i,j)).val = i.val*g.right+j.val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [← he,matrix_eq_ofFn,List.getElem?_ofFn,dif_pos (finProdFinEquiv (i,j)).isLt]
  change some (g.edge (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = some (g.edge i j)
  rw [Equiv.symm_apply_apply]

noncomputable def machine : Machine := full.machine input output

theorem machine_exec (g : BipartiteInput) :
    machine.execute o (((4*g.left+5)+((4*g.right+5)+work (matrix g) 0 0))+1) g.encode =
      some (stream (matrix g) 0 0) := by
  have h := full_exec (o := o) (matrix g) g.left g.right
  have hs : state (unary g.left ++ unary g.right ++ matrix g) 0 0 [] [] [] =
      update (fun _ => []) input g.encode := by
    funext t; cases t <;> simp [state,BipartiteInput.encode,matrix]
  rw [hs] at h
  simpa [machine,state] using h.machine (inp := input) (out := output)

theorem matrix_edge_emitted (g : BipartiteInput) (i : Fin g.left) (j : Fin g.right) :
    i.val*g.right+j.val ∈ (entries (matrix g) 0 0).map Prod.snd ↔ g.edge i j = true := by
  rw [entries_positions]
  constructor
  · rintro ⟨n,hn,he⟩
    have hn' : n = i.val*g.right+j.val := by omega
    subst n
    rw [matrix_get] at hn
    exact Option.some.inj hn
  · intro he
    exact ⟨i.val*g.right+j.val,by rw [matrix_get,he],by omega⟩

theorem encoded_length (g : BipartiteInput) :
    g.encode.length = g.left+g.right+2+(matrix g).length := by
  simp [BipartiteInput.encode,matrix,unary]; omega

theorem machine_work_bound (g : BipartiteInput) :
    ((4*g.left+5)+((4*g.right+5)+work (matrix g) 0 0))+1 ≤
      40*(g.encode.length+1)^2 := by
  have h := work_bound (matrix g) 0 0
  have he := encoded_length g
  have hm : (matrix g).length ≤ g.encode.length := by omega
  have hl : g.left+g.right ≤ g.encode.length := by omega
  simp only [Nat.zero_add,Nat.add_zero,Nat.mul_zero] at h
  have hm2 : (matrix g).length^2 ≤ g.encode.length^2 := Nat.pow_le_pow_left hm 2
  nlinarith

theorem machine_output_bound (g : BipartiteInput) :
    (stream (matrix g) 0 0).length ≤ 4*(g.encode.length+1)^2 := by
  have h := stream_length_bound (matrix g) 0 0
  have he := encoded_length g
  have hm : (matrix g).length ≤ g.encode.length := by omega
  have hm2 : (matrix g).length^2 ≤ g.encode.length^2 := Nat.pow_le_pow_left hm 2
  simp only [Nat.zero_add,Nat.add_zero] at h
  nlinarith

#print axioms machine_work_bound
#print axioms matrix_edge_emitted
#print axioms machine_exec
#print axioms matrix_eq_ofFn
#print axioms entries_positions
#print axioms entries_ordinals
#print axioms stream_entries
#print axioms full_exec
#print axioms work_bound
#print axioms stream_length_bound
#print axioms emit_exec
#print axioms scan_exec
end HomHardness.Blocks.EdgeStream
