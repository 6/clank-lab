import HomRowClauseMachine
import HomRelCode

namespace HomHardness.Blocks

theorem rowLitsWord_ofFn (k m : ℕ) (c x : Fin k → ℕ) :
    rowLitsWord m (List.ofFn c) (List.ofFn x) =
      (List.ofFn fun i => unary (x i*m+c i)++[false]).flatten := by
  induction k with
  | zero => simp [rowLitsWord]
  | succ k ih =>
    simp only [List.ofFn_succ,rowLitsWord,List.flatten_cons]
    rw [ih]

theorem rowWord_standard {k n : ℕ} (x : Fin k → Fin n) :
    rowWord (List.ofFn (fun i => (x i).val))=HomRelCode.rowCode x := by
  unfold rowWord HomRelCode.rowCode
  have h : (List.ofFn x).map Fin.val=List.ofFn (fun i => (x i).val) := by simp [Function.comp_def]
  rw [← h,List.flatMap_map]
  rfl

/-- The emitted clause is exactly the ordinary one-hot forbidden-target-tuple
clause, including nullary relation symbols and repeated source vertices. -/
theorem rowClause_standard {k n m : ℕ} (c : Fin k → Fin m) (x : Fin k → Fin n) :
    unary (List.ofFn (fun i => (c i).val)).length ++
      rowLitsWord m (List.ofFn (fun i => (c i).val)) (List.ofFn (fun i => (x i).val)) =
    unary k ++ (List.ofFn fun i =>
      unary (finProdFinEquiv (x i,c i)).val++[false]).flatten := by
  rw [rowLitsWord_ofFn]
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

/-- A linear bound in the actual explicit row encoding; the target tuple and
number of target values are fixed constants of the reduction. -/
theorem rowLitsCost_bound (m : ℕ) (cs xs : List ℕ) (hlen : xs.length=cs.length) :
    rowLitsCost m cs xs ≤ (3*m+10+cs.sum)*(rowWord xs).length+1 := by
  induction cs generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero hlen
    simp [hx,rowLitsCost,rowWord]
  | cons c cs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hi := ih xs (by simpa using hlen)
      simp only [rowLitsCost,rowWord,List.flatMap_cons,List.length_append,unary,
        List.length_replicate,List.length_singleton,List.sum_cons] at *
      have hc : 0 ≤ c * (List.flatMap unary xs).length := Nat.zero_le _
      nlinarith only [hi,hc]

end HomHardness.Blocks

#print axioms HomHardness.Blocks.rowClause_standard
#print axioms HomHardness.Blocks.rowLitsCost_bound
