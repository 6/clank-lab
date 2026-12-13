import Result

/- An independent statement of Theorem 1 in terms of players and labels. -/
noncomputable section
namespace Challenge

abbrev Scale := ℕ → ℝ
def positive (a : Scale) := ∀ s, 1 ≤ s → 0 < a s
def decreasing (a : Scale) := ∀ s, 1 ≤ s → a (s + 1) < a s
def constantTail (a : Scale) := ∀ s, 2 ≤ s → a s = a 2
def hospitable (a : Scale) :=
  ∀ s : ℕ, 2 ≤ s → ((s : ℝ) - 1) * a s ≤ s * a (s + 1)
def fractional : Scale := fun s => 1 / s

variable {V L : Type}
def symmetric (w : V → V → ℝ) :=
  (∀ i, w i i = 0) ∧ ∀ i j, w i j = w j i

variable [Fintype V] [DecidableEq L]
def payoff (a : Scale) (w : V → V → ℝ) (p : V → L) (i : V) : ℝ :=
  let C := Finset.univ.filter fun j => p j = p i
  a C.card * ∑ j ∈ C, w i j

def move (a : Scale) (w : V → V → ℝ) (p q : V → L) :=
  ∃ i, p i ≠ q i ∧ (∀ j, j ≠ i → p j = q j) ∧
    payoff a w p i < payoff a w q i ∧
    ∀ j, p j = q i → payoff a w p j ≤ payoff a w q j

def terminates (a : Scale) (w : V → V → ℝ) (T : Type) [DecidableEq T] :=
  ¬ ∃ p : ℕ → V → T, ∀ t, move a w (p t) (p (t + 1))

def universal (a : Scale) (nonnegative : Bool) :=
  ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : V → V → ℝ),
    symmetric w → (nonnegative = true → ∀ i j, 0 ≤ w i j) → terminates a w L

theorem convergence :
    ((∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : V → V → ℝ),
      symmetric w → (∀ i j, w i j = 0 ∨ w i j = 1) →
      (∀ a, positive a → decreasing a → terminates a w L) ∧
      (0 < Fintype.card V → ∀ (p : ℕ → V → L) (r : ℕ),
        (∀ t < r, move fractional w (p t) (p (t + 1))) → r < Fintype.card V ^ 3)) ∧
    (∀ a, positive a → hospitable a →
      (universal a false ↔ constantTail a) ∧ (universal a true ↔ constantTail a))) ∧
    (∀ a, positive a → (universal a false ↔ constantTail a)) :=
  Club.result

example : constantTail (fun _ => 1) := by intro s _; rfl
example : fractional 2 = 1 / 2 := by norm_num [fractional]
example : ¬ constantTail fractional := by
  intro h
  have e := h 3 (by decide)
  norm_num [fractional] at e

-- The second player joins the first. Both payoffs rise from zero to one half.
example : move fractional (fun i j : Bool => if i = j then 0 else 1)
    (fun i => i) (fun _ => false) := by
  refine ⟨true, by decide, ?_, ?_, ?_⟩
  · intro j hj
    cases j <;> simp_all
  · norm_num [payoff, fractional, Finset.filter_insert, Finset.filter_singleton,
      show (Finset.univ : Finset Bool) = {false, true} by decide]
  · intro j hj
    change j = false at hj
    subst j
    norm_num [payoff, fractional, Finset.filter_insert, Finset.filter_singleton,
      show (Finset.univ : Finset Bool) = {false, true} by decide]

/-- info: 'Challenge.convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.convergence

end Challenge
