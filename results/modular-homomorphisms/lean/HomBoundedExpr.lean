import HomOperational
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Bounded-value oracle expressions. Short unrestricted combining functions
carry no cost certificate. These syntax trees instead specify each actual
finite unary or binary table operation used in a left-to-right evaluation. -/
namespace HomBoundedExpr
open HomHardness
universe u v
abbrev Val (b : ℕ) := Fin (b + 1)

inductive Expr (Q : Type u) (b : ℕ)
  | lit (x : Val b)
  | ask (q : Q)
  | map (f : Val b → Val b) (x : Expr Q b)
  | pair (f : Val b → Val b → Val b) (x y : Expr Q b)

namespace Expr
variable {Q : Type u} {R : Type v} {b : ℕ}

def eval (oracle : Q → Val b) : Expr Q b → Val b
  | .lit x => x
  | .ask q => oracle q
  | .map f x => f (eval oracle x)
  | .pair f x y => f (eval oracle x) (eval oracle y)

/-- Register zero contains the result. A right operand needs one extra live register. -/
def extra : Expr Q b → ℕ
  | .lit _ | .ask _ => 0
  | .map _ x => x.extra
  | .pair _ x y => max x.extra (y.extra+1)

/-- One operation per constructor plus the written length of every oracle word. -/
def work (size : Q → ℕ) : Expr Q b → ℕ
  | .lit _ => 1
  | .ask q => size q+1
  | .map _ x => x.work size+1
  | .pair _ x y => x.work size+y.work size+1

def bind (g : Q → Expr R b) : Expr Q b → Expr R b
  | .lit v => .lit v
  | .ask q => g q
  | .map f x => .map f (x.bind g)
  | .pair f x y => .pair f (x.bind g) (y.bind g)

theorem eval_bind (g : Q → Expr R b) (o : R → Val b) (e : Expr Q b) :
    (e.bind g).eval o = e.eval (fun q => (g q).eval o) := by
  induction e <;> simp_all [bind,eval]

theorem extra_bind_le (g : Q → Expr R b) (k : ℕ) (hg : ∀ q, (g q).extra ≤ k)
    (e : Expr Q b) : (e.bind g).extra ≤ e.extra + k := by
  induction e with
  | lit => simp [bind,extra]
  | ask q => simpa [bind,extra] using hg q
  | map _ _ ih => exact ih
  | pair _ x y ihx ihy =>
    simp only [bind,extra]
    omega

def fold {I : Type} (term : I → Expr Q b) (op : I → Val b → Val b → Val b)
    (xs : List I) (z : Expr Q b) : Expr Q b :=
  xs.foldl (fun acc i => pair (op i) acc (term i)) z

theorem eval_fold {I : Type} (o : Q → Val b) (term : I → Expr Q b)
    (op : I → Val b → Val b → Val b) (xs : List I) (z : Expr Q b) :
    (fold term op xs z).eval o = xs.foldl (fun acc i => op i acc ((term i).eval o)) (z.eval o) := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => exact ih _

theorem extra_fold_le {I : Type} (term : I → Expr Q b)
    (op : I → Val b → Val b → Val b) (k : ℕ) (xs : List I) (z : Expr Q b)
    (hz : z.extra ≤ k) (ht : ∀ i ∈ xs, (term i).extra + 1 ≤ k) :
    (fold term op xs z).extra ≤ k := by
  induction xs generalizing z with
  | nil => exact hz
  | cons i is ih =>
    apply ih (pair (op i) z (term i))
    · exact max_le hz (ht i List.mem_cons_self)
    · exact fun j hj => ht j (List.mem_cons_of_mem _ hj)

theorem work_fold {I : Type} (size : Q → ℕ) (term : I → Expr Q b)
    (op : I → Val b → Val b → Val b) (xs : List I) (z : Expr Q b) :
    (fold term op xs z).work size = z.work size + (xs.map (fun i => (term i).work size+1)).sum := by
  induction xs generalizing z with
  | nil => simp [fold]
  | cons i is ih =>
    change (fold _ _ is (pair (op i) z (term i))).work size = _
    rw [ih]
    simp only [work, List.map_cons, List.sum_cons]
    omega

end Expr

inductive Action (S : Type v) (Q : Type u) (b : ℕ)
  | update (f : S → S)
  | ask (q : Q) (f : S → Val b → S)

namespace Action
variable {S : Type v} {Q : Type u} {b : ℕ}

def run (o : Q → Val b) (s : S) : Action S Q b → S
  | .update f => f s
  | .ask q f => f s (o q)

def cost (size : Q → ℕ) : Action S Q b → ℕ
  | .update _ => 1
  | .ask q _ => size q+1

def execute (o : Q → Val b) (s : S) (xs : List (Action S Q b)) : S :=
  xs.foldl (run o) s

theorem execute_append (o : Q → Val b) (s : S) (xs ys : List (Action S Q b)) :
    execute o s (xs++ys) = execute o (execute o s xs) ys :=
  List.foldl_append

end Action

namespace Expr
variable {Q : Type u} {b k : ℕ}
abbrev Bank (k b : ℕ) := Fin (k+1) → Val b

/-- An in-bounds register and an arbitrary default for unreachable branches of the compiler. -/
def reg (k j : ℕ) : Fin (k+1) := ⟨j % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def emit (k : ℕ) (j : ℕ) : Expr Q b → List (Action (Bank k b) Q b)
  | .lit x => [.update (fun s => Function.update s (reg k j) x)]
  | .ask q => [.ask q (fun s x => Function.update s (reg k j) x)]
  | .map f x => x.emit k j ++ [.update (fun s => Function.update s (reg k j) (f (s (reg k j))))]
  | .pair f x y => x.emit k j ++ y.emit k (j+1) ++
      [.update (fun s => Function.update s (reg k j) (f (s (reg k j)) (s (reg k (j+1)))))]

theorem emit_cost (size : Q → ℕ) (e : Expr Q b) (k j : ℕ) :
    ((e.emit k j).map (Action.cost size)).sum = e.work size := by
  induction e generalizing j with
  | lit | ask => simp [emit,Action.cost,work]
  | map _ _ ih => simp [emit,Action.cost,work,ih]
  | pair _ _ _ ihx ihy => simp [emit,Action.cost,work,ihx,ihy,Nat.add_assoc]

private theorem reg_val {k j : ℕ} (h : j ≤ k) : (reg k j).val = j :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

private theorem reg_ne {k j : ℕ} (hj : j ≤ k) (i : Fin (k+1)) (hi : i.val < j) :
    i ≠ reg k j := fun h => by rw [h,reg_val hj] at hi; omega

/-- Executing an expression writes its value to j and leaves every lower register intact. -/
theorem emit_correct (o : Q → Val b) (e : Expr Q b) (k j : ℕ) (h : j+e.extra ≤ k)
    (s : Bank k b) :
    let t := Action.execute o s (e.emit k j)
    (t (reg k j) = e.eval o) ∧ (∀ i : Fin (k+1), i.val < j → t i = s i) := by
  induction e generalizing j s with
  | lit x =>
    simpa [emit, Action.execute, Action.run, eval] using
      (show Function.update s (reg k j) x (reg k j) = x ∧ ∀ i : Fin (k+1), i.val < j →
        Function.update s (reg k j) x i = s i from
          ⟨Function.update_self .., fun i hi => Function.update_of_ne (reg_ne (by simpa [extra] using h) i hi) ..⟩)
  | ask q =>
    simpa [emit, Action.execute, Action.run, eval] using
      (show Function.update s (reg k j) (o q) (reg k j) = o q ∧ ∀ i : Fin (k+1), i.val < j →
        Function.update s (reg k j) (o q) i = s i from
          ⟨Function.update_self .., fun i hi => Function.update_of_ne (reg_ne (by simpa [extra] using h) i hi) ..⟩)
  | map f x ih =>
    obtain ⟨hv,hi⟩ := ih j h s
    simp only [emit, Action.execute, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Action.run, Function.update_self, eval]
    refine ⟨congrArg f hv, fun i ilt => ?_⟩
    rw [Function.update_of_ne (reg_ne (by omega) i ilt)]
    exact hi i ilt
  | pair f x y ihx ihy =>
    simp only [extra] at h
    have hx : j+x.extra ≤ k := by omega
    have hy : (j+1)+y.extra ≤ k := by omega
    let sx := Action.execute o s (x.emit k j)
    let sy := Action.execute o sx (y.emit k (j+1))
    obtain ⟨vx,px⟩ := ihx j hx s
    obtain ⟨vy,py⟩ := ihy (j+1) hy sx
    have hold : sy (reg k j) = x.eval o :=
      (py (reg k j) (by rw [reg_val (by omega)]; omega)).trans vx
    have hright : sy (reg k (j+1)) = y.eval o := vy
    simp only [emit, Action.execute, List.foldl_append, List.foldl_cons, List.foldl_nil, Action.run]
    change Function.update sy (reg k j) (f (sy (reg k j)) (sy (reg k (j+1)))) (reg k j) = _ ∧
      ∀ i : Fin (k+1), i.val < j → Function.update sy (reg k j)
        (f (sy (reg k j)) (sy (reg k (j+1)))) i = s i
    constructor
    · rw [Function.update_self,hold,hright]; rfl
    · intro i hi
      rw [Function.update_of_ne (reg_ne (by omega) i hi)]
      exact (py i (by omega)).trans (px i hi)

end Expr
end HomBoundedExpr

#print axioms HomBoundedExpr.Expr.eval_bind
#print axioms HomBoundedExpr.Expr.extra_bind_le
#print axioms HomBoundedExpr.Expr.eval_fold
#print axioms HomBoundedExpr.Expr.extra_fold_le
#print axioms HomBoundedExpr.Expr.work_fold
#print axioms HomBoundedExpr.Expr.emit_correct
#print axioms HomBoundedExpr.Expr.emit_cost
