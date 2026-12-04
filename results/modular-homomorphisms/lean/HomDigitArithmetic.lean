import HomFoldArithmetic
import HomCostTotal

open HomTransfer HomRelDigits HomDigits HomCost HomBoundedExpr
open scoped BigOperators

namespace HomArithmetic
noncomputable section
open Classical

universe u
variable {σ : Signature.{u}} {A : Type} {b p a : ℕ}

/-- Charge one unit for each operand, each node, and every literal query bit. -/
def bill {Q : Type*} (size : Q → ℕ) : HomCost.Tree Q → ℕ
  | .pure _ => 1
  | .query q => 1 + size q
  | @HomCost.Tree.node _ I _ children _ => 1 + ∑ i : I, (bill size (children i)+1)

theorem bill_le {Q : Type*} (t : HomCost.Tree Q) (size : Q → ℕ) (m : ℕ)
    (h : t.fits size m) : bill size t + 1 ≤ (m+2)*t.nodes := by
  induction t with
  | pure => simp [bill,HomCost.Tree.nodes]
  | query q => simpa [bill,HomCost.Tree.nodes,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (show size q+2 ≤ m+2 from Nat.add_le_add_right h 2)
  | @node I _ children f ih =>
    simp only [bill,HomCost.Tree.nodes, Nat.mul_add,Nat.mul_one,Finset.mul_sum]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => ih i (h i))
    omega

theorem bill_rename {Q R : Type*} (f : Q → R) (size : R → ℕ) (t : HomCost.Tree Q) :
    bill size (t.bind (fun q => .query (f q))) = bill (size ∘ f) t := by
  induction t with
  | pure | query => rfl
  | node _ _ ih => simp [bill,HomCost.Tree.bind,ih]

variable [Fintype A] [LinearOrder A]

def guessExpr {n k : ℕ} (S : Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (guess : Fin k → DifferenceGuess A n) : Expr (PinnedQuery σ A) b :=
  if PinConsistent (queryPins pin guess) then
    .ask (PinnedQuery.of (queryRelations S guess) (selectPin (queryPins pin guess)))
  else .lit 0

def digitExpr [NeZero p] (hp : p ≤ b) {n : ℕ} (S : Relations σ (Fin n))
    {P : Set (Fin n)} (pin : P → A) (j : ℕ) : Expr (PinnedQuery σ A) b :=
  weighted (q := p) hp (I := Fin (p^j-1) → DifferenceGuess A n)
    (fun _ => 1) (guessExpr S pin)

theorem digit_correct [NeZero p] (hp : p ≤ b) {n : ℕ} (S : Relations σ (Fin n))
    {P : Set (Fin n)} (pin : P → A) (j : ℕ) (o : PinnedQuery σ A → Val b) :
    ((digitExpr hp S pin j).eval o).val =
      (digitTree S pin p j).eval (fun Q => (o Q).val) := by
  unfold digitExpr digitTree
  rw [weighted_eval]
  simp only [HomCost.Tree.eval,one_mul,sum_mod_terms]
  rw [← ZMod.val_natCast]
  simp only [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold guessExpr
  split <;> rfl

theorem digit_extra [NeZero p] (hp : p ≤ b) {n : ℕ} (S : Relations σ (Fin n))
    {P : Set (Fin n)} (pin : P → A) (j : ℕ) : (digitExpr hp S pin j).extra ≤ 1 := by
  apply weighted_extra _ _ _ 0
  intro i
  unfold guessExpr
  split <;> exact Nat.zero_le _

theorem digit_work [NeZero p] (hp : p ≤ b) {n : ℕ} (S : Relations σ (Fin n))
    {P : Set (Fin n)} (pin : P → A) (j : ℕ) (size : PinnedQuery σ A → ℕ) :
    (digitExpr hp S pin j).work size = bill size (digitTree S pin p j) := by
  rw [digitExpr,weighted_work,digitTree,bill]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold guessExpr
  split <;> simp [Expr.work,bill,Nat.add_comm]

def liftExpr [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b) (S : Query σ) :
    Expr (PinnedQuery σ A) b :=
  letI := Fintype.ofFinite S.Vertex
  let e := (Fintype.equivFin S.Vertex).symm
  let pin : (∅ : Set S.Vertex) → A := fun x => False.elim x.property
  weighted hq (I := Digits a) (fun j => ((p ^ j.val : ℕ) : ZMod (p^a)))
    (fun j => digitExpr hp (labelRelations S.rows e) (labelPin e pin) j.val)

theorem lift_correct_mod [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (S : Query σ) (o : PinnedQuery σ A → Val b) :
    ((liftExpr hp hq S).eval o).val = (liftTree p a S).eval (fun Q => (o Q).val) % (p^a) := by
  unfold liftExpr liftTree
  rw [weighted_nat]
  simp only [digit_correct,HomCost.Tree.eval]

theorem lift_extra [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b) (S : Query σ) :
    (liftExpr (A := A) hp hq S).extra ≤ 2 := by
  apply weighted_extra _ _ _ 1
  exact fun _ => digit_extra ..

theorem lift_work [NeZero p] [NeZero (p^a)] (hp : p ≤ b) (hq : p^a ≤ b)
    (S : Query σ) (size : PinnedQuery σ A → ℕ) :
    (liftExpr hp hq S).work size = bill size (liftTree p a S) := by
  unfold liftExpr liftTree
  rw [weighted_work]
  simp only [bill,digit_work]

end
end HomArithmetic

#print axioms HomArithmetic.bill_le
#print axioms HomArithmetic.digit_correct
#print axioms HomArithmetic.digit_extra
#print axioms HomArithmetic.digit_work
#print axioms HomArithmetic.lift_correct_mod
#print axioms HomArithmetic.lift_extra
#print axioms HomArithmetic.lift_work
