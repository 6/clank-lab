import HomDigitArithmetic

open HomTransfer HomRelDigits HomCost HomBoundedExpr
open scoped BigOperators

namespace HomArithmetic
noncomputable section
universe u
variable {σ : Signature.{u}} {b p a : ℕ} [NeZero p] [NeZero (p^a)]

theorem expr_work_rename {Q R : Type*} {c : ℕ} (f : Q → R) (w : R → ℕ) (e : Expr Q c) :
    (e.bind (fun x => .ask (f x))).work w = e.work (w ∘ f) := by
  induction e <;> simp_all [Expr.bind, Expr.work, Function.comp_def]

def targetExpr (hp : p ≤ b) (hq : p^a ≤ b) (T : WeightedHost.{u,0} σ) (S : Query σ) :
    Expr (PinnedQuery σ T.Vertex) b :=
  letI := Fintype.ofFinite T.Vertex
  let e := Fintype.equivFin T.Vertex
  letI := LinearOrder.lift' e e.injective
  liftExpr hp hq S

theorem target_eval_mod (hp : p ≤ b) (hq : p^a ≤ b) (T : WeightedHost.{u,0} σ)
    (S : Query σ) (o : PinnedQuery σ T.Vertex → Val b) :
    ((targetExpr hp hq T S).eval o).val =
      (targetLiftTree p a T S).eval (fun x => (o x).val) % (p^a) := by
  letI := Fintype.ofFinite T.Vertex
  let e := Fintype.equivFin T.Vertex
  letI := LinearOrder.lift' e e.injective
  unfold targetExpr targetLiftTree
  exact lift_correct_mod ..

theorem target_extra (hp : p ≤ b) (hq : p^a ≤ b) (T : WeightedHost.{u,0} σ) (S : Query σ) :
    (targetExpr hp hq T S).extra ≤ 2 := by
  letI := Fintype.ofFinite T.Vertex
  let e := Fintype.equivFin T.Vertex
  letI := LinearOrder.lift' e e.injective
  unfold targetExpr
  exact lift_extra ..

theorem target_work (hp : p ≤ b) (hq : p^a ≤ b) (T : WeightedHost.{u,0} σ)
    (S : Query σ) (w : PinnedQuery σ T.Vertex → ℕ) :
    (targetExpr hp hq T S).work w = bill w (targetLiftTree p a T S) := by
  letI := Fintype.ofFinite T.Vertex
  let e := Fintype.equivFin T.Vertex
  letI := LinearOrder.lift' e e.injective
  unfold targetExpr targetLiftTree
  exact lift_work ..

def forwardExpr (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (S : Query σ) : Expr (ForwardQuery L) b :=
  weighted hq (fun i : Fin L.length => (L[i].coefficient : ZMod (p^a)))
    (fun i => (targetExpr hp hq L[i] S).bind (fun Q => .ask ⟨i,Q⟩))

theorem forward_eval (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (S : Query σ) (o : ForwardQuery L → Val b) :
    ((forwardExpr hp hq L S).eval o).val = (forwardTree p a L S).eval (fun Q => (o Q).val) := by
  unfold forwardExpr forwardTree
  rw [weighted_nat]
  simp only [Expr.eval_bind, Expr.eval, target_eval_mod, HomCost.Tree.eval, HomCost.Tree.eval_bind]
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  simp [ZMod.natCast_mod]

theorem forward_extra (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (S : Query σ) : (forwardExpr hp hq L S).extra ≤ 3 := by
  apply weighted_extra _ _ _ 2
  intro i
  have hr := Expr.extra_bind_le (fun Q : PinnedQuery σ L[i].Vertex =>
    (Expr.ask ⟨i,Q⟩ : Expr (ForwardQuery L) b)) 0 (fun _ => Nat.zero_le _) (targetExpr hp hq L[i] S)
  exact (by simpa using hr : _ ≤ _).trans (target_extra hp hq L[i] S)

theorem forward_work (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (S : Query σ) (w : ForwardQuery L → ℕ) :
    (forwardExpr hp hq L S).work w = bill w (forwardTree p a L S) := by
  unfold forwardExpr forwardTree
  rw [weighted_work]
  simp only [bill, bill_rename, expr_work_rename, target_work]

end
end HomArithmetic

#print axioms HomArithmetic.target_eval_mod
#print axioms HomArithmetic.forward_eval
#print axioms HomArithmetic.forward_extra
#print axioms HomArithmetic.forward_work
