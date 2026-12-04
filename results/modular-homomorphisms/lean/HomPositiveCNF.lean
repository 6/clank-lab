import HomBoundedEmitter
import Mathlib.Logic.Equiv.Fin.Basic

namespace HomHardness.BoundedEmitter

/-- The complete positive one-hot CNF component, with exactly the literal indices
used in HomExplicitSAT.compile. No negative, relation or pin clauses are included. -/
def positive (n m : ℕ) : CNF :=
  ⟨n*m, (List.finRange n).map fun x =>
    List.ofFn fun c : Fin m => (finProdFinEquiv (x,c), true)⟩

private theorem literals_ofFn (k j : ℕ) :
    literals k j = (List.ofFn fun i : Fin j => unary (k+i.val) ++ [true]).flatten := by
  induction j generalizing k with
  | zero => simp [literals]
  | succ j ih =>
    simp only [literals, List.ofFn_succ, List.flatten_cons]
    rw [ih]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem rows_ofFn (m k n : ℕ) :
    rows m k n = (List.ofFn fun x : Fin n =>
      unary m ++ literals (k+x.val*m) m).flatten := by
  induction n generalizing k with
  | zero => simp [rows]
  | succ n ih =>
    simp only [rows, List.ofFn_succ, List.flatten_cons]
    rw [ih]
    simp [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem flatMap_ofFn {α β : Type} (n : ℕ) (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.flatMap_cons, List.flatten_cons]; rw [ih]

theorem positive_encode (n m : ℕ) :
    (positive n m).encode = unary (n*m) ++ unary n ++ rows m 0 n := by
  simp only [positive, CNF.encode, List.length_map, List.length_finRange,
    List.flatMap_map]
  rw [rows_ofFn]
  congr 1
  rw [← List.ofFn_id]
  rw [flatMap_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext x
  simp only [List.length_ofFn]
  rw [flatMap_ofFn, literals_ofFn]
  congr 3
  funext c
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem machine_positive (m n : ℕ) (suffix : Word) (o : Word → Option ℕ) :
    (machine m).execute o ((7*m*m+17*m+45)*(1+(unary n ++ suffix).length)^2)
      (unary n ++ suffix) = some ((positive n m).encode) := by
  rw [positive_encode]
  exact machine_execute m n suffix o

/-- Physical polynomial-time preprocessing for any legal input encoding whose
first field is the unary number of vertices. The suffix is arbitrary table data. -/
theorem polyWordMap_prefix {I : Type} (m : ℕ) (encode : I → Word)
    (vertices : I → ℕ) (suffix : I → Word)
    (h : ∀ x, encode x = unary (vertices x) ++ suffix x) :
    PolyWordMap encode CNF.encode (fun x => positive (vertices x) m) := by
  refine ⟨machine m, 7*m*m+17*m+45, 2, ?_⟩
  intro x
  rw [h x]
  exact machine_positive m (vertices x) (suffix x) (fun _ => none)

end HomHardness.BoundedEmitter

#print axioms HomHardness.BoundedEmitter.machine_positive
