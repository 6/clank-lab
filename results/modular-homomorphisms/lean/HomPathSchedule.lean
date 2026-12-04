import HomPathMatrix

namespace HomHardness.Blocks.PathMatrix
open Function PathAddresses

def values (l r i j q : ℕ) : Counter → ℕ
  | .left => l
  | .right => r
  | .row => i
  | .col => j
  | .ordinal => q

theorem advance_values (l r i j q : ℕ) (b : Bool) :
    advance (values l r i j q) b = values l r i (j+1) (q+if b then 1 else 0) := by
  funext c; cases c <;> simp [advance,values]

theorem rowEnd_values (l r i q : ℕ) (bits : Word) :
    rowEnd (values l r i 0 q) bits = values l r (i+1) 0 (q+bits.count true) := by
  funext c; cases c <;> simp [rowEnd,final_counters,values]

def keys : List Word → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | b::bs, i => (EdgeStream.selected b 0).map (fun j => (i,j)) ++ keys bs (i+1)

def scheduled (l r n : ℕ) (es : List ((ℕ × ℕ) × ℕ)) : Word :=
  es.flatMap (fun e => (steps n).flatMap (rowWord (values l r e.1.1 e.1.2 e.2) n))

theorem selected_length (bits : Word) (j : ℕ) :
    (EdgeStream.selected bits j).length = bits.count true := by
  induction bits generalizing j with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [EdgeStream.selected,ih,List.count_cons]

theorem column_schedule (l r i j q n : ℕ) (bits : Word) :
    stream n bits (values l r i j q) =
      scheduled l r n (((EdgeStream.selected bits j).map (fun k => (i,k))).zipIdx q).reverse := by
  induction bits generalizing j q with
  | nil => rfl
  | cons b bits ih =>
    cases b <;> simp [stream,advance_values,added,EdgeStream.selected,ih,scheduled,List.zipIdx_map,List.flatMap_append]

theorem grid_schedule (l r i q n : ℕ) (bs : List Word) :
    gridStream n bs (values l r i 0 q) = scheduled l r n ((keys bs i).zipIdx q).reverse := by
  induction bs generalizing i q with
  | nil => rfl
  | cons b bs ih =>
    rw [gridStream,rowEnd_values,ih,column_schedule]
    simp [keys,List.zipIdx_append,List.reverse_append,scheduled,List.flatMap_append,selected_length]

open BipartiteInput GeneralPathEncoding

theorem keys_ofFn {L : ℕ} (f : Fin L → Word) (r : ℕ) :
    keys (List.ofFn f) r =
      (List.ofFn (fun i : Fin L => (EdgeStream.selected (f i) 0).map (fun j => (r+i.val,j)))).flatten := by
  induction L generalizing r with
  | zero => simp [keys]
  | succ L ih =>
    rw [List.ofFn_succ,keys,List.ofFn_succ,List.flatten_cons,ih]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem selected_row (g : BipartiteInput) (i : Fin g.left) :
    EdgeStream.selected (List.ofFn (fun j : Fin g.right => g.edge i j)) 0 =
      ((List.ofFn (fun j : Fin g.right => j)).filter (fun j => g.edge i j)).map Fin.val := by
  have h := EdgeStream.selected_map (List.ofFn (fun j : Fin g.right => j)) Fin.val
    (fun j => g.edge i j) 0 (by simp [List.map_ofFn,List.ofFn_eq_map,List.range_eq_range'])
  simpa only [List.map_ofFn,Function.comp_def] using h

theorem keys_edges (g : BipartiteInput) : keys (matrixRows g) 0 =
    (edges g).map (fun e => (e.1.val,e.2.val)) := by
  rw [EdgeStream.edges_eq_active]
  unfold PathEncoding.active PathEncoding.positions matrixRows
  rw [keys_ofFn]
  simp only [selected_row,List.filter_flatten,List.filter_map,List.map_flatten,List.map_ofFn,
    Function.comp_def,List.map_map,Nat.zero_add]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [show List.ofFn (fun j : Fin g.right => (i,j)) =
    (List.ofFn (fun j : Fin g.right => j)).map (fun j => (i,j)) by simp only [List.map_ofFn]; rfl]
  rw [List.filter_map,List.map_map]
  rfl

theorem actual_schedule (n : ℕ) (g : BipartiteInput) :
    gridStream n (matrixRows g) (initial g.left g.right) =
      scheduled g.left g.right n
        (((edges g).zipIdx.map (fun e => ((e.1.1.val,e.1.2.val),e.2))).reverse) := by
  have hi : initial g.left g.right=values g.left g.right 0 0 0 := by
    funext c; cases c <;> rfl
  rw [hi,grid_schedule,keys_edges,List.zipIdx_map]
  rfl

theorem zipIdx_ofFn {α : Type} (xs : List α) : xs.zipIdx =
    List.ofFn (fun i : Fin xs.length => (xs.get i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem values_eq_counters (g : BipartiteInput) (e : Fin (edges g).length) :
    values g.left g.right ((edges g).get e).1.val ((edges g).get e).2.val e.val =
      counters g e := by
  funext c
  cases c <;> rfl

def edgeCodeWord (g : BipartiteInput) (n : ℕ) (e : Fin (edges g).length) : Word :=
  (List.ofFn (fun i : Fin (n+1) =>
    unary (code g n (HomPathQueries.pathVertex g.edgeSet n (edgeEquiv g e) i.castSucc)).val ++
    unary (code g n (HomPathQueries.pathVertex g.edgeSet n (edgeEquiv g e) i.succ)).val)).flatten

theorem actual_code_words (n : ℕ) (g : BipartiteInput) :
    gridStream n (matrixRows g) (initial g.left g.right) =
      (List.ofFn (edgeCodeWord g n)).reverse.flatten := by
  rw [actual_schedule,zipIdx_ofFn]
  simp only [scheduled,List.flatMap_def,List.map_reverse,List.map_map,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.reverse
  apply congrArg List.ofFn
  funext e
  simp only [values_eq_counters]
  exact edge_table_word g n e

theorem machine_code_words {o : Word → Option ℕ} (n : ℕ) (g : BipartiteInput) :
    (machine n).execute o
      (((4*g.left+5)+((4*g.right+5)+((5*g.left+2)+
        gridWork n (matrixRows g) (initial g.left g.right))))+1) g.encode =
      some (List.ofFn (edgeCodeWord g n)).reverse.flatten := by
  rw [machine_exec,actual_code_words]

#print axioms machine_code_words
#print axioms actual_code_words
#print axioms actual_schedule
#print axioms keys_edges
end HomHardness.Blocks.PathMatrix
