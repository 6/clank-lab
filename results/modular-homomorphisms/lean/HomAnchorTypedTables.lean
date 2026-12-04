import HomAnchorTableMap
import HomAnchorDictPhysical

/-! The physical anchor table is the standard encoded table of the mathematical quotient.
The fixed host rows precede the varying source rows, preserving all multiplicities. -/
namespace HomAnchorTables
open HomTransfer HomHardness HomHardness.Blocks HomQueryTables HomAnchorDense HomRelCode
open HomAnchorRowMap (rowWord dataWord dict state table tableFuel)
open HomDenseNumbering

variable {sig : Signature.{0}} {n h k : ℕ} {o : Word → Option ℕ}

def lists (rows : List (Vector (Fin n) k)) := rows.map fun v => List.ofFn v.get
def freeLabel (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) (i : Fin n) :=
  (label pins F (.inr i)).val
def hostLabel (F : Finset (Finset (Fin h))) (i : Fin h) := (number (hostEdges F) i).val
def hostWord (T : Rows sig h) (F : Finset (Finset (Fin h))) (r : sig.Symbol) :=
  dataWord (hostLabel F) (lists (T r))

theorem lists_length (rows : List (Vector (Fin n) k)) (xs : List (Fin n)) (hx : xs∈lists rows) :
    xs.length=k := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  simp

theorem mapped_word {m : ℕ} (g : Fin n → Fin m) (v : Vector (Fin n) k) :
    rowCode (fun i => g (v.get i))=rowWord (fun i => (g i).val) (List.ofFn v.get) := by
  change (List.ofFn (g ∘ v.get)).flatMap vertexCode=_
  rw [← List.map_ofFn]
  simp only [List.flatMap_map,rowWord]
  rfl

theorem original_word (rows : List (Vector (Fin n) k)) :
    dataWord Fin.val (lists rows)=(rows.map Vector.get).flatMap rowCode := by
  simp only [dataWord,lists,List.flatMap_map,rowWord,rowCode,vertexCode]
  rfl

theorem anchor_word (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (r : sig.Symbol) :
    ((input S T pins F).rows r).flatMap rowCode=
      hostWord T F r++dataWord (freeLabel pins F) (lists (S r)) := by
  simp only [input,anchorInputRows,List.map_append,List.flatMap_append,List.map_map,List.flatMap_map,
    hostWord,dataWord,lists]
  congr 1
  · apply List.flatMap_congr
    intro v _
    have hh : (Vector.get ∘ Vector.map (fun x => label pins F (anchorDecode x)) ∘
        Vector.map (fun x => anchorEncode (.inl x))) v = fun i => label pins F (.inl (v.get i)) := by
      funext i
      simp [Vector.get,Function.comp_def]
    rw [hh]
    rw [mapped_word (fun a => label pins F (.inl a)) v]
    simp only [hostLabel,label_host_value]
    rfl
  · apply List.flatMap_congr
    intro v _
    have hh : (Vector.get ∘ Vector.map (fun x => label pins F (anchorDecode x)) ∘
        Vector.map (fun x => anchorEncode (.inr x))) v = fun i => label pins F (.inr (v.get i)) := by
      funext i
      simp [Vector.get,Function.comp_def]
    rw [hh]
    exact mapped_word (fun a => label pins F (.inr a)) v

theorem typed_table (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (r : sig.Symbol) (tail w : Word) :
    Executes o (table (sig.arity r) (T r).length (hostWord T F r))
      (state (dict (freeLabel pins F)) (tableCode ((S r).map Vector.get)++tail) w 0)
      (tableFuel (T r).length (hostWord T F r) (freeLabel pins F) (lists (S r)))
      (state (dict (freeLabel pins F)) tail ((tableCode ((input S T pins F).rows r)).reverse++w) 0) := by
  have he := HomAnchorRowMap.table_exec (o := o) (sig.arity r) (T r).length (hostWord T F r)
    (freeLabel pins F) (lists (S r)) (lists_length _) tail w
  rw [original_word] at he
  simp only [tableCode,input_row_count,anchor_word,List.length_map,lists] at he ⊢
  simpa only [List.append_assoc] using he

def tables (T : Rows sig h) (F : Finset (Finset (Fin h))) : List sig.Symbol → Block HomAnchorRowMap.Bank
  | [] => .skip
  | r::rs => .seq (table (sig.arity r) (T r).length (hostWord T F r)) (tables T F rs)
def work (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) : List sig.Symbol → ℕ
  | [] => 1
  | r::rs => tableFuel (T r).length (hostWord T F r) (freeLabel pins F) (lists (S r))+
    work S T pins F rs

theorem typed_tables (S : Rows sig n) (T : Rows sig h) (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) (symbols : List sig.Symbol) (tail w : Word) :
    Executes o (tables T F symbols)
      (state (dict (freeLabel pins F)) (codeRows symbols (fun r => (S r).map Vector.get)++tail) w 0)
      (work S T pins F symbols)
      (state (dict (freeLabel pins F)) tail ((codeRows symbols (input S T pins F).rows).reverse++w) 0) := by
  induction symbols generalizing w with
  | nil => simpa [tables,work,codeRows] using (Executes.skip (o := o)
      (state (dict (freeLabel pins F)) tail w 0))
  | cons r rs ih =>
    have h₁ := typed_table (o := o) S T pins F r
      (codeRows rs (fun j => (S j).map Vector.get)++tail) w
    have h₂ := ih ((tableCode ((input S T pins F).rows r)).reverse++w)
    simpa only [tables,work,codeRows,List.flatMap_cons,List.reverse_append,List.append_assoc] using
      Executes.seq h₁ h₂

end HomAnchorTables

#print axioms HomAnchorTables.typed_table
#print axioms HomAnchorTables.typed_tables
