import HomQuotientTable

/-! A literal machine reads the entire vertex header and relation tables of a digit query.
The original signature is finite and fixed. The rows, isolated vertices and their names come
from the input tape. The work bound includes copying the unread source suffix between passes. -/
namespace HomDigitLabels.QueryMachine
open HomHardness HomHardness.Blocks HomDigitLabels.RowMachine HomDigitLabels.CopyTable
open HomTransfer HomRelCode HomRelDigits HomDigits
variable {A : Type} [LinearOrder A] {b n : ℕ} {o : Word → Option ℕ}

def header (b : ℕ) : Block (T b) :=
  .seq (.copy master src tmp) (.seq ((one (0 : Fin (b+1))).reindex Sum.inl) finish)

def headerFuel (c : ℕ → ℕ) (b n : ℕ) (tail : Word) :=
  let m := unary n ++ tail
  (5*m.length+2)+(tokenFuel c b 0 n+finishFuel m tail 0)

theorem header_exec (g : Fin b → DifferenceGuess A n) (w tail : Word) :
    Executes o (header b)
      (σ (fun j => (g j).coordinate.val) w [] 0 (unary n ++ tail) 0)
      (headerFuel (coords g) b n tail)
      (σ (fun j => (g j).coordinate.val)
        ((unary (base (coords g) b n)).reverse ++ w) [] 0 tail 0) := by
  let u : Fin b → ℕ := fun j => (g j).coordinate.val
  let m := unary n ++ tail
  have h₁ := copy_exec (o := o) (master : T b) src tmp
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e) (σ u w [] 0 m 0) rfl
  change Executes _ _ _ (5*m.length+2) (Function.update _ src (m++[])) at h₁
  rw [List.append_nil,upd_src] at h₁
  have h₂ := lift_exec (one_exec (o := o) (0 : Fin (b+1)) n (coords g) w tail 0) m 0
  simp only [Fin.val_zero,cuts,Nat.add_zero,coords_fin] at h₂
  have h₃ := finish_exec (o := o) u ((unary (base (coords g) b n)).reverse ++ w) tail m 0
  exact Executes.seq h₁ (Executes.seq h₂ h₃)

theorem header_cost (g : Fin b → DifferenceGuess A n) (tail : Word) :
    headerFuel (coords g) b n tail ≤ (40*b+50)*(n+tail.length+1) := by
  have hc (j : ℕ) (hj : j<b) : coords g j≤n := by simp [coords,hj]
  have hp := HomDigitLabels.Physical.fuel_bound (coords g) b n 0 n (by omega) (by omega) hc
  simp only [headerFuel,tokenFuel,finishFuel,unary,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  nlinarith

variable {sig : Signature.{0}}

def query (g : Fin b → DifferenceGuess A n) (rows : ∀ r, List (HomExplicitSAT.Row sig r n)) :
    Input sig := ⟨base (coords g) b n,fun r => mappedRows g (rows r)⟩

def tables (b : ℕ) : List sig.Symbol → Block (T b)
  | [] => .skip
  | r::rs => .seq (allCopies (initCopies b) (Fin.last b) (sig.arity r)) (tables b rs)

def tablesFuel (g : Fin b → DifferenceGuess A n) (rows : ∀ r, List (HomExplicitSAT.Row sig r n))
    (tail : Word) : List sig.Symbol → ℕ
  | [] => 1
  | r::rs =>
    allFuel (initCopies b) (Fin.last b) (coords g) ((rows r).map numbers)
      (codeRows rs rows ++ tail) + tablesFuel g rows tail rs

theorem tables_exec (g : Fin b → DifferenceGuess A n) (rows : ∀ r, List (HomExplicitSAT.Row sig r n))
    (symbols : List sig.Symbol) (w tail : Word) :
    Executes o (tables b symbols)
      (σ (fun j => (g j).coordinate.val) w [] 0 (codeRows symbols rows ++ tail) 0)
      (tablesFuel g rows tail symbols)
      (σ (fun j => (g j).coordinate.val)
        ((codeRows symbols (query g rows).rows).reverse ++ w) [] 0 tail 0) := by
  induction symbols generalizing w with
  | nil => simpa [codeRows,tables,tablesFuel] using
      (Executes.skip (o := o) (σ (fun j => (g j).coordinate.val) w [] 0 tail 0))
  | cons r rs ih =>
    have h₁ := physical_table (o := o) g (rows r) w (codeRows rs rows ++ tail)
    have h₂ := ih ((tableCode (mappedRows g (rows r))).reverse ++ w)
    simpa only [tables,tablesFuel,codeRows,List.flatMap_cons,List.reverse_append,query,
      List.append_assoc] using Executes.seq h₁ h₂

def tablesConstant (b : ℕ) : List sig.Symbol → ℕ
  | [] => 1
  | r::rs => (2*b+7)*(sig.arity r*(40*b+13)+50) + tablesConstant b rs

theorem tables_cost (g : Fin b → DifferenceGuess A n) (rows : ∀ r, List (HomExplicitSAT.Row sig r n))
    (symbols : List sig.Symbol) (tail : Word) (N : ℕ)
    (hn : n+(codeRows symbols rows).length+tail.length≤N) :
    tablesFuel g rows tail symbols≤tablesConstant b symbols*(N+1)^2 := by
  induction symbols with
  | nil => simp only [tablesFuel,tablesConstant,one_mul]; nlinarith
  | cons r rs ih =>
    have hs : n+(tableCode (rows r)).length+(codeRows rs rows ++ tail).length≤N := by
      simpa [codeRows,Nat.add_assoc] using hn
    have ht : n+(codeRows rs rows).length+tail.length≤N := by
      rw [List.length_append] at hs
      omega
    have h₁ := physical_table_cost g (rows r) (codeRows rs rows ++ tail)
    have h₂ := ih ht
    have hp := Nat.pow_le_pow_left (Nat.succ_le_succ hs) 2
    have h₃ := Nat.mul_le_mul_left ((2*b+7)*(sig.arity r*(40*b+13)+50)) hp
    rw [Nat.mul_assoc] at h₃
    simpa only [tablesFuel,tablesConstant,Nat.add_mul,Nat.mul_assoc] using
      Nat.add_le_add (h₁.trans h₃) h₂

def program (b : ℕ) (symbols : List sig.Symbol) : Block (T b) := .seq (header b) (tables b symbols)

def work (g : Fin b → DifferenceGuess A n) (rows : ∀ r, List (HomExplicitSAT.Row sig r n))
    (symbols : List sig.Symbol) (tail : Word) :=
  headerFuel (coords g) b n (codeRows symbols rows ++ tail) + tablesFuel g rows tail symbols

theorem physical_query (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (w tail : Word) :
    Executes o (program b symbols)
      (σ (fun j => (g j).coordinate.val) w [] 0 (x.encode symbols ++ tail) 0)
      (work g x.rows symbols tail)
      (σ (fun j => (g j).coordinate.val)
        (((query g x.rows).encode symbols).reverse ++ w) [] 0 tail 0) := by
  have h₁ := header_exec (o := o) g w (codeRows symbols x.rows ++ tail)
  have h₂ := tables_exec (o := o) g x.rows symbols
    ((unary (base (coords g) b x.vertices)).reverse ++ w) tail
  simpa only [program,work,Input.encode,query,List.reverse_append,List.append_assoc] using
    Executes.seq h₁ h₂

theorem physical_query_cost (x : Input sig) (g : Fin b → DifferenceGuess A x.vertices)
    (symbols : List sig.Symbol) (tail : Word) :
    work g x.rows symbols tail ≤ (40*b+50+tablesConstant b symbols)*
      ((x.encode symbols).length+tail.length+1)^2 := by
  let N := (x.encode symbols).length+tail.length
  have h := header_cost g (codeRows symbols x.rows ++ tail)
  have hn : x.vertices+(codeRows symbols x.rows).length+tail.length≤N := by
    simp [N,Input.encode,unary]
  have ht := tables_cost g x.rows symbols tail N hn
  have hs : x.vertices+(codeRows symbols x.rows ++ tail).length+1≤N+1 := by
    rw [List.length_append]
    omega
  have h₁ := Nat.mul_le_mul_left (40*b+50) (hs.trans (show N+1≤(N+1)^2 by nlinarith))
  unfold work
  rw [Nat.add_mul]
  exact Nat.add_le_add (h.trans h₁) ht

end HomDigitLabels.QueryMachine

#print axioms HomDigitLabels.QueryMachine.physical_query
#print axioms HomDigitLabels.QueryMachine.physical_query_cost
