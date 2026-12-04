import HomForwardArithmetic

open HomTransfer HomRelDigits HomCost HomBoundedExpr
open scoped BigOperators

namespace HomArithmetic
noncomputable section
open Classical
universe u
variable {σ : Signature.{u}} {A : Type} {b p a q : ℕ}

/-- Signed anchor inclusion-exclusion, with each accumulator reduced modulo q. -/
def anchorExpr [NeZero q] (hq : q ≤ b) (T : Relations σ A) [Finite A]
    (S : PinnedQuery σ A) : Expr (Query σ) b :=
  letI := Fintype.ofFinite A
  weighted hq (fun F : AnchorChoices A => (-1 : ZMod q)^F.val.card)
    (fun F => .ask (Query.of (anchorQuotient S.source.rows T S.pin F.val)))

theorem anchor_eval [NeZero q] (hq : q ≤ b) (T : Relations σ A) [Finite A]
    (S : PinnedQuery σ A) (o : Query σ → Val b) :
    ((anchorExpr hq T S).eval o).val = (anchorTree q T S).eval (fun Q => (o Q).val) := by
  letI := Fintype.ofFinite A
  unfold anchorExpr anchorTree
  rw [weighted_eval]
  rfl

theorem anchor_extra [NeZero q] (hq : q ≤ b) (T : Relations σ A) [Finite A]
    (S : PinnedQuery σ A) : (anchorExpr hq T S).extra ≤ 1 := by
  letI := Fintype.ofFinite A
  apply weighted_extra _ _ _ 0
  intro F
  exact Nat.zero_le _

theorem anchor_work [NeZero q] (hq : q ≤ b) (T : Relations σ A) [Finite A]
    (S : PinnedQuery σ A) (size : Query σ → ℕ) :
    (anchorExpr hq T S).work size = bill size (anchorTree q T S) := by
  letI := Fintype.ofFinite A
  unfold anchorExpr anchorTree
  rw [weighted_work]
  simp only [Expr.work, bill, Nat.add_comm]

/-- The anchor operator sees an oracle value only through its residue. -/
theorem anchor_congr_mod (T : Relations σ A) [Finite A] (S : PinnedQuery σ A)
    (f g : Query σ → ℕ) (h : ∀ Q, f Q % q = g Q % q) :
    (anchorTree q T S).eval f = (anchorTree q T S).eval g := by
  letI := Fintype.ofFinite A
  unfold anchorTree
  simp only [Tree.eval]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  rw [← ZMod.natCast_mod (f _) q, h, ZMod.natCast_mod]


variable [NeZero p] [NeZero (p^a)]

private theorem remaining {n : ℕ} {i j : Fin n} (h : i < j) :
    n-j.val < n-i.val := by
  have : i.val < j.val := h
  have := j.isLt
  omega

/-- Fixed finite residue-table correction; division occurs on the chosen natural residue. -/
def recoveryPair (hp : p ≤ b) {T : WeightedHost.{u,0} σ}
    (d : SurvivorDiagonal p a T) (observed larger : Val b) : Val b :=
  residue hp ((((correctedResidue (p^a) observed.val larger.val / p^d.valuation : ℕ) : ZMod p)
    * (d.unit : ZMod p)⁻¹))

/-- Descending recovery expanded into bounded finite-register expressions. -/
def recoverExpr (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) : Expr (Query σ) b :=
  .pair (recoveryPair hp (diagonal i))
    (anchorExpr hq L[i].relations S)
    (weighted hq (fun j : Later L i => (L[j.val].coefficient : ZMod (p^a)))
      (fun j => (anchorExpr hq L[i].relations S).bind (fun Q =>
        (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val))))
termination_by L.length-i.val
decreasing_by exact remaining (later_index j)

/-- Exact recovery despite the inner digit lift's equality being only modulo p^a. -/
theorem recover_eval (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) (o : Query σ → Val b) :
    ((recoverExpr hp hq L diagonal i S).eval o).val =
      (recoverTree L diagonal i S).eval (fun Q => (o Q).val) := by
  have hchild (j : Later L i) (Q : Query σ) :
      (((targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val)).eval o).val =
        ((targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val)).eval
          (fun Q => (o Q).val) % (p^a) := by
    rw [Expr.eval_bind, target_eval_mod, Tree.eval_bind]
    congr 1
    apply congrArg ((targetLiftTree p a L[j.val] Q).eval)
    funext W
    exact recover_eval hp hq L diagonal j.val W o
  have hbranch (j : Later L i) :
      (((anchorExpr hq L[i].relations S).bind (fun Q =>
        (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val))).eval o).val =
      ((anchorTree (p^a) L[i].relations S).bind (fun Q =>
        (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val))).eval
          (fun Q => (o Q).val) := by
    rw [Expr.eval_bind, anchor_eval, Tree.eval_bind]
    apply anchor_congr_mod
    intro Q
    rw [hchild]
    exact Nat.mod_mod _ _
  rw [recoverExpr, recoverTree]
  simp only [Expr.eval, Tree.eval, recoveryPair, residue]
  rw [anchor_eval, weighted_eval]
  simp only [hbranch]
termination_by L.length-i.val
decreasing_by exact remaining (later_index j)


/-- The finite host list, not the input size, bounds the number of live residue registers. -/
theorem recover_extra (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) :
    (recoverExpr hp hq L diagonal i S).extra ≤ 5*(L.length-i.val)+1 := by
  have hremaining (j : Later L i) := remaining (later_index j)
  have hrec (j : Later L i) (W : PinnedQuery σ L[j.val].Vertex) :=
    recover_extra hp hq L diagonal j.val W
  have hbound (j : Later L i) :
      5*(L.length-j.val.val)+1 ≤ 5*(L.length-i.val)-4 := by
    have hj := hremaining j
    have hi := i.isLt
    omega
  have htarget (j : Later L i) (Q : Query σ) :
      ((targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val)).extra ≤
        5*(L.length-i.val)-2 := by
    have hb := Expr.extra_bind_le (recoverExpr hp hq L diagonal j.val)
      (5*(L.length-i.val)-4) (fun W => (hrec j W).trans (hbound j)) (targetExpr hp hq L[j.val] Q)
    have ht := target_extra hp hq L[j.val] Q
    have hi := i.isLt
    omega
  have hanchor (j : Later L i) :
      ((anchorExpr hq L[i].relations S).bind (fun Q =>
        (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val))).extra ≤
        5*(L.length-i.val)-1 := by
    have hb := Expr.extra_bind_le (fun Q =>
      (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val))
      (5*(L.length-i.val)-2) (htarget j) (anchorExpr hq L[i].relations S)
    have ha := anchor_extra hq L[i].relations S
    have hi := i.isLt
    omega
  have hw := weighted_extra hq (fun j : Later L i => (L[j.val].coefficient : ZMod (p^a)))
    (fun j => (anchorExpr hq L[i].relations S).bind (fun Q =>
      (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val)))
    (5*(L.length-i.val)-1) hanchor
  rw [recoverExpr]
  simp only [Expr.extra]
  have ha := anchor_extra hq L[i].relations S
  have hi := i.isLt
  omega
termination_by L.length-i.val
decreasing_by exact remaining (later_index j)


private theorem expr_work_pos {Q : Type*} {c : ℕ} (e : Expr Q c) (w : Q → ℕ) :
    0 < e.work w := by
  cases e <;> simp only [Expr.work] <;> omega

private theorem expr_work_bind {Q R : Type*} {c : ℕ} (e : Expr Q c)
    (g : Q → Expr R c) (w : R → ℕ) :
    (e.bind g).work w = e.work (fun q => (g q).work w - 1) := by
  induction e with
  | lit => rfl
  | ask q =>
    simp only [Expr.bind, Expr.work]
    have := expr_work_pos (g q) w
    omega
  | map f x ih => simp only [Expr.bind, Expr.work, ih]
  | pair f x y ihx ihy => simp only [Expr.bind, Expr.work, ihx, ihy]

private theorem bill_pos {Q : Type*} (t : HomCost.Tree Q) (w : Q → ℕ) : 0 < bill w t := by
  cases t <;> simp only [bill] <;> omega

private theorem bill_bind {Q R : Type*} (t : HomCost.Tree Q) (g : Q → HomCost.Tree R) (w : R → ℕ) :
    bill w (t.bind g) = bill (fun q => bill w (g q)-1) t := by
  induction t with
  | pure => rfl
  | query q =>
    simp only [Tree.bind, bill]
    have := bill_pos (g q) w
    omega
  | node children combine ih => simp only [Tree.bind, bill, ih]

/-- Substitution preserves exact work receipts, including the literal query payload cost. -/
theorem bind_work {Q R : Type*} {c : ℕ} (e : Expr Q c) (t : HomCost.Tree Q)
    (g : Q → Expr R c) (s : Q → HomCost.Tree R) (w : R → ℕ)
    (he : ∀ w, e.work w = bill w t) (hg : ∀ q, (g q).work w = bill w (s q)) :
    (e.bind g).work w = bill w (t.bind s) := by
  rw [expr_work_bind, he, bill_bind]
  apply congrArg (fun z => bill z t)
  funext q
  rw [hg]

/-- Every actual residue operation and every query bit is charged by the original tree bill. -/
theorem recover_work (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) (w : Query σ → ℕ) :
    (recoverExpr hp hq L diagonal i S).work w = bill w (recoverTree L diagonal i S) := by
  have htarget (j : Later L i) (Q : Query σ) :
      ((targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val)).work w =
      bill w ((targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val)) := by
    apply bind_work _ _ _ _ _ (target_work hp hq L[j.val] Q)
    intro W
    exact recover_work hp hq L diagonal j.val W w
  have hbranch (j : Later L i) :
      ((anchorExpr hq L[i].relations S).bind (fun Q =>
        (targetExpr hp hq L[j.val] Q).bind (recoverExpr hp hq L diagonal j.val))).work w =
      bill w ((anchorTree (p^a) L[i].relations S).bind (fun Q =>
        (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val))) := by
    exact bind_work _ _ _ _ _ (anchor_work hq L[i].relations S) (htarget j)
  rw [recoverExpr, recoverTree]
  simp only [Expr.work, weighted_work, anchor_work, hbranch, bill, Fintype.sum_option]
  omega
termination_by L.length-i.val
decreasing_by exact remaining (later_index j)


/-- A uniform finite bank of 5*|L|+2 registers suffices at every input. -/
theorem recover_emit_correct (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) (o : Query σ → Val b)
    (s : Expr.Bank (5*L.length+1) b) :
    ((Action.execute o s ((recoverExpr hp hq L diagonal i S).emit (5*L.length+1) 0))
      (Expr.reg (5*L.length+1) 0)).val =
      (recoverTree L diagonal i S).eval (fun Q => (o Q).val) := by
  have he := recover_extra hp hq L diagonal i S
  have hn : L.length-i.val ≤ L.length := Nat.sub_le _ _
  have hb : 0+(recoverExpr hp hq L diagonal i S).extra ≤ 5*L.length+1 := by omega
  have hm := Expr.emit_correct o (recoverExpr hp hq L diagonal i S) (5*L.length+1) 0 hb s
  rw [hm.1]
  exact recover_eval hp hq L diagonal i S o

theorem recover_emit_cost (hp : p ≤ b) (hq : p^a ≤ b) (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) (w : Query σ → ℕ) :
    (((recoverExpr hp hq L diagonal i S).emit (5*L.length+1) 0).map
      (Action.cost w)).sum = bill w (recoverTree L diagonal i S) := by
  rw [Expr.emit_cost, recover_work]

/-- Polynomial charged work, with constants depending only on the fixed list and moduli. -/
theorem recover_work_poly [Fintype σ.Symbol] (hp : p ≤ b) (hq : p^a ≤ b)
    (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length) :
    ∃ C D : ℕ, ∀ S : PinnedQuery σ L[i].Vertex,
      (recoverExpr hp hq L diagonal i S).work Query.size ≤ C*(S.size+1)^D := by
  obtain ⟨C,D,K,h⟩ := recoverTree_total (p := p) (a := a) (NeZero.pos p) L diagonal i
  refine ⟨(K+2)*C,D+1,fun S => ?_⟩
  obtain ⟨hn,hfit⟩ := h S
  rw [recover_work]
  have hb := bill_le (recoverTree L diagonal i S) Query.size (K*(S.size+1)) hfit
  have hm : K*(S.size+1)+2 ≤ (K+2)*(S.size+1) := by nlinarith
  calc
    bill Query.size (recoverTree L diagonal i S)
      ≤ (K*(S.size+1)+2)*(recoverTree L diagonal i S).nodes := by omega
    _ ≤ ((K+2)*(S.size+1))*(C*(S.size+1)^D) := Nat.mul_le_mul hm hn
    _ = (K+2)*C*(S.size+1)^(D+1) := by rw [pow_succ]; ring

end
end HomArithmetic

#print axioms HomArithmetic.anchor_eval
#print axioms HomArithmetic.anchor_congr_mod
#print axioms HomArithmetic.recover_eval
#print axioms HomArithmetic.recover_extra
#print axioms HomArithmetic.recover_work
#print axioms HomArithmetic.recover_emit_correct
#print axioms HomArithmetic.recover_emit_cost
#print axioms HomArithmetic.recover_work_poly
