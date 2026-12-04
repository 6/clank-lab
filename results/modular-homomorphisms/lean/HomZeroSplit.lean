import HomQuotientQuery

/-! The zero-witness instance of the checked quotient pass splits an ordinary input from
its unread pin suffix and leaves the original structure on the reverse-output tape. -/
namespace HomZeroSplit
open HomTransfer HomHardness HomHardness.Blocks HomRelDigits HomDigits HomRelCode
open HomDigitLabels HomDigitLabels.QueryMachine HomDigitLabels.CopyTable HomDigitLabels.RowMachine
variable {sig : Signature.{0}} {n k : ℕ} {o : Word → Option ℕ}

def emptyGuess (n : ℕ) : Fin 0 → DifferenceGuess ℕ n := Fin.elim0

theorem zero_vertex (x : Fin n) :
    (label (emptyGuess n) (Fin.last 0,x)).val=x.val := by
  simp [label,base_formula,cuts]
theorem zero_row (v : Fin k → Fin n) :
    rowCode (mapped (emptyGuess n) (Fin.last 0) v)=rowCode v := by
  have hh : (vertexCode ∘ mapped (emptyGuess n) (Fin.last 0) v)=vertexCode ∘ v := by
    funext j
    exact congrArg unary (zero_vertex (v j))
  change (List.ofFn (mapped (emptyGuess n) (Fin.last 0) v)).flatMap vertexCode=
    (List.ofFn v).flatMap vertexCode
  have hm : List.map vertexCode (List.ofFn (mapped (emptyGuess n) (Fin.last 0) v))=
      List.map vertexCode (List.ofFn v) := by
    rw [List.map_ofFn,List.map_ofFn,hh]
  exact congrArg List.flatten hm

theorem zero_rows (vs : List (Fin k → Fin n)) :
    tableCode (mappedRows (emptyGuess n) vs)=tableCode vs := by
  simp only [mappedRows,allIndices,initCopies,List.finRange_zero,List.map_nil,
    List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,tableCode,List.length_map]
  congr 1
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro v _
  exact zero_row v

theorem encode_id (x : Input sig) (symbols : List sig.Symbol) :
    (query (emptyGuess x.vertices) x.rows).encode symbols=x.encode symbols := by
  simp only [Input.encode,query,base_formula,Finset.range_zero,Finset.sum_empty,Nat.add_zero]
  congr 1
  unfold codeRows
  apply List.flatMap_congr
  intro r _
  exact zero_rows (x.rows r)

theorem split_exec (x : Input sig) (symbols : List sig.Symbol) (tail w : Word) :
    Executes o (program 0 symbols) (σ Fin.elim0 w [] 0 (x.encode symbols ++ tail) 0)
      (work (emptyGuess x.vertices) x.rows symbols tail)
      (σ Fin.elim0 ((x.encode symbols).reverse++w) [] 0 tail 0) := by
  have h := physical_query (o := o) x (emptyGuess x.vertices) symbols w tail
  rw [encode_id] at h
  have hz : (fun j => ((emptyGuess x.vertices) j).coordinate.val) = (Fin.elim0 : Fin 0 → ℕ) :=
    by funext j; exact j.elim0
  rwa [hz] at h

end HomZeroSplit

#print axioms HomZeroSplit.split_exec
#print axioms HomZeroSplit.encode_id
