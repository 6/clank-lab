import HomBoundedExpr
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Fixed residue registers for finite weighted sums. Index sets can grow with
the query. Their size affects the number of additions, independently of the fixed register count. -/
namespace HomBoundedExpr
open scoped BigOperators
universe u
variable {Q : Type u} {I : Type} [Fintype I] {b q : ℕ} [NeZero q]

def residue (hq : q ≤ b) (z : ZMod q) : Val b :=
  ⟨z.val, Nat.lt_succ_of_le (z.val_lt.le.trans hq)⟩

def addWeighted (hq : q ≤ b) (c : ZMod q) (z x : Val b) : Val b :=
  residue hq ((z.val : ZMod q) + c * x.val)

noncomputable def weighted (hq : q ≤ b) (c : I → ZMod q) (t : I → Expr Q b) : Expr Q b :=
  Expr.fold t (fun i => addWeighted hq (c i)) Finset.univ.toList (.lit (residue hq 0))

omit [Fintype I] in
private theorem fold_residue (hq : q ≤ b) (c : I → ZMod q) (v : I → Val b)
    (xs : List I) (z : ZMod q) :
    xs.foldl (fun acc i => addWeighted hq (c i) acc (v i)) (residue hq z) =
      residue hq (z + (xs.map (fun i => c i * (v i).val)).sum) := by
  induction xs generalizing z with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    change List.foldl _ (residue hq ((z.val : ZMod q)+c i*(v i).val)) is = _
    rw [ZMod.natCast_zmod_val,ih,add_assoc]

theorem weighted_eval (hq : q ≤ b) (c : I → ZMod q) (t : I → Expr Q b) (o : Q → Val b) :
    ((weighted hq c t).eval o).val = (∑ i, c i * ((t i).eval o).val).val := by
  rw [weighted,Expr.eval_fold]
  change (List.foldl _ (residue hq 0) _).val = _
  rw [fold_residue]
  simp [residue]

theorem weighted_nat (hq : q ≤ b) (c : I → ℕ) (t : I → Expr Q b) (o : Q → Val b) :
    ((weighted hq (fun i => (c i : ZMod q)) t).eval o).val =
      (∑ i, c i * ((t i).eval o).val) % q := by
  rw [weighted_eval, ← ZMod.val_natCast]
  simp

theorem weighted_extra (hq : q ≤ b) (c : I → ZMod q) (t : I → Expr Q b)
    (d : ℕ) (ht : ∀ i, (t i).extra ≤ d) : (weighted hq c t).extra ≤ d+1 := by
  exact Expr.extra_fold_le t _ _ _ _ (Nat.zero_le _) (fun i _ => Nat.succ_le_succ (ht i))

theorem weighted_work (hq : q ≤ b) (c : I → ZMod q) (t : I → Expr Q b) (size : Q → ℕ) :
    (weighted hq c t).work size = 1 + ∑ i, ((t i).work size+1) := by
  rw [weighted,Expr.work_fold]
  simp [Expr.work]

omit [NeZero q] in
/-- Taking residues child by child preserves the residue of their sum. -/
theorem sum_mod_terms (v : I → ℕ) : (∑ i, v i % q) % q = (∑ i, v i) % q := by
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  simp [ZMod.natCast_mod]

end HomBoundedExpr

#print axioms HomBoundedExpr.weighted_eval
#print axioms HomBoundedExpr.weighted_nat
#print axioms HomBoundedExpr.weighted_extra
#print axioms HomBoundedExpr.weighted_work
