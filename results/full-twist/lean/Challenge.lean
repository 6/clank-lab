import Converse

/- Each letter is an index and a sign (true for positive). Spokes.Cong
   closes the moves under equivalence, contexts and inverse cancellation.
   Spokes.Artin n supplies distant commutations and adjacent braid relations.
   Both inductive definitions are at the start of Spokes.lean. -/
namespace Challenge

abbrev Edge := ℕ × ℕ
abbrev Word := List (ℕ × Bool)
def s (i : ℕ) : Word := [(i,true)]
def twist (u : Word) (k : ℕ) := u ++ (s k ++ s k) ++ u.reverse.map fun (i,b) => (i,!b)
def A (e : Edge) := twist ((List.range' (e.1+1) (e.2-e.1-1)).reverse.flatMap s) e.1
def B (e : Edge) := twist ((List.range' e.1 (e.2-e.1-1)).flatMap s) (e.2-1)

def listing (n : ℕ) (w : List Edge) :=
  w.Nodup ∧ ∀ i j, (i,j) ∈ w ↔ 1 ≤ i ∧ i < j ∧ j ≤ n
def around (a b d : ℕ) :=
  a < b ∧ b < d ∨ b < d ∧ d < a ∨ d < a ∧ a < b
def cyclic (n : ℕ) (w : List Edge) :=
  w.Nodup ∧ (∀ i j, (i,j) ∈ w ↔ 1 ≤ i ∧ i < j ∧ j ≤ n) ∧
  ∀ i j k, 1 ≤ i → i < j → j < k → k ≤ n →
    around (w.idxOf (i,j)) (w.idxOf (j,k)) (w.idxOf (i,k))

-- The half twist starts empty and appends the row n, ..., 1 at step n+1.
example : Spokes.half 0 = [] := rfl
example (n : ℕ) : Spokes.half (n+1) =
    Spokes.half n ++ (List.range' 1 n).reverse.flatMap s := rfl
def full (n : ℕ) (v : Word) :=
  Spokes.Cong (Spokes.Artin n) v (Spokes.half n ++ Spokes.half n)

theorem fullTwist (n : ℕ) (hn : 1 ≤ n) (w : List Edge) (h : listing n w) :
    (full n (w.flatMap B) ↔ cyclic n w) ∧
    (full n (w.reverse.flatMap A) ↔ cyclic n w) :=
  ⟨Spokes.increasing_full_twist_iff n hn w h, Spokes.full_twist_iff n hn w h⟩

example : B (1,3) = [(1,true),(2,true),(2,true),(1,false)] := rfl
example : A (1,3) = [(2,true),(1,true),(1,true),(2,false)] := rfl
example : Spokes.half 3 = [(1,true),(2,true),(1,true)] := rfl
example : around 2 0 1 := by unfold around; decide
example : ¬ around 0 2 1 := by unfold around; decide

/-- info: 'Challenge.fullTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.fullTwist

end Challenge

/-- info: 'Spokes.cyclic_full_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spokes.cyclic_full_twist

/-- info: 'Spokes.cyclic_full_twist_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spokes.cyclic_full_twist_explicit

/-- info: 'Spokes.increasing_full_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spokes.increasing_full_twist

/-- info: 'Spokes.full_twist_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spokes.full_twist_iff

/-- info: 'Spokes.increasing_full_twist_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spokes.increasing_full_twist_iff
