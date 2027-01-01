import SR.Final
import SR.Sanity

/-! The two theorems of the paper, stated from definitions written out in this
file, followed by a check of the axioms used. Nothing beyond Lean's core
library is needed to read the statements.

Vertices are natural numbers. A set of edges is a Boolean function of two
vertices. Player 1 moves first. The target graph is `K₆ ∖ K₄`. -/
namespace Challenge

/-- A set of edges on the vertices `0, 1, 2, …`. -/
abbrev Edges := Nat → Nat → Bool

/-- `E` together with the edge `uv`, in both orientations. -/
def add (E : Edges) (u v : Nat) : Edges :=
  fun a b => E a b || (a == u && b == v) || (a == v && b == u)

/-- Six different vertices. -/
def Distinct (x y a b c d : Nat) : Prop :=
  x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- `E` contains `K₆ ∖ K₄`: an edge `xy` and four common neighbors of `x` and `y`. -/
def HasTarget (E : Edges) : Prop :=
  ∃ x y a b c d, Distinct x y a b c d ∧ E x y = true ∧
    E x a = true ∧ E y a = true ∧ E x b = true ∧ E y b = true ∧
    E x c = true ∧ E y c = true ∧ E x d = true ∧ E y d = true

/-- The edge `uv` joins two different vertices and neither player owns it. -/
def Open (E₁ E₂ : Edges) (u v : Nat) : Prop := u ≠ v ∧ E₁ u v = false ∧ E₂ u v = false

/-- No edges. -/
def none : Edges := fun _ _ => false

/-- Player 1 is to move on the complete graph with vertex set `V`, owning `E₁`
against `E₂`. She can force owning the target before Player 2 does, within `N`
of her own moves. By recursion on `N`: with no moves left she can't, and `WinsN`
is the same statement with one move fewer. -/
def Wins (V : Nat → Prop) (N : Nat) : Edges → Edges → Prop :=
  Nat.rec (motive := fun _ => Edges → Edges → Prop)
    (fun _ _ => False)
    (fun _ WinsN E₁ E₂ => ∃ u v, V u ∧ V v ∧ Open E₁ E₂ u v ∧
      (HasTarget (add E₁ u v) ∨
        ((∃ s t, V s ∧ V t ∧ Open (add E₁ u v) E₂ s t) ∧
         ∀ s t, V s → V t → Open (add E₁ u v) E₂ s t →
          ¬ HasTarget (add E₂ s t) ∧ WinsN (add E₁ u v) (add E₂ s t))))
    N

/-- The edges owned by Player 1 and by Player 2 after `t` rounds, when Player 1
plays `π 0, π 1, …` and Player 2 answers by the rule `σ`, which sees both
players' edges. -/
def play (σ : Edges → Edges → Nat × Nat) (π : Nat → Nat × Nat) : Nat → Edges × Edges
  | 0 => (none, none)
  | t+1 =>
    let E₁ := add (play σ π t).1 (π t).1 (π t).2
    let E₂ := (play σ π t).2
    (E₁, add E₂ (σ E₁ E₂).1 (σ E₁ E₂).2)

/-- Against every sequence of legal moves of Player 1, as long as Player 2 has
not completed the target, neither has Player 1, and the answer of `σ` is legal. -/
def Holds (σ : Edges → Edges → Nat × Nat) : Prop :=
  ∀ π T, (∀ t, t ≤ T → Open (play σ π t).1 (play σ π t).2 (π t).1 (π t).2) →
    (∀ t, t ≤ T → ¬ HasTarget (play σ π t).2) →
    let E₁ := add (play σ π T).1 (π T).1 (π T).2
    let E₂ := (play σ π T).2
    ¬ HasTarget E₁ ∧ Open E₁ E₂ (σ E₁ E₂).1 (σ E₁ E₂).2

private theorem wins_iff (V : Nat → Prop) (N : Nat) :
    ∀ E₁ E₂, Wins V N E₁ E₂ ↔ SR.P1Wins V N ⟨E₁, E₂⟩ := by
  induction N with
  | zero => intro _ _; exact Iff.rfl
  | succ N ih =>
    intro E₁ E₂
    constructor
    · rintro ⟨u, v, hu, hv, ho, h | ⟨h, k⟩⟩
      · exact ⟨u, v, hu, hv, ho, Or.inl h⟩
      · exact ⟨u, v, hu, hv, ho, Or.inr ⟨h, fun s t a b c =>
          ⟨(k s t a b c).1, (ih _ _).mp (k s t a b c).2⟩⟩⟩
    · rintro ⟨u, v, hu, hv, ho, h | ⟨h, k⟩⟩
      · exact ⟨u, v, hu, hv, ho, Or.inl h⟩
      · exact ⟨u, v, hu, hv, ho, Or.inr ⟨h, fun s t a b c =>
          ⟨(k s t a b c).1, (ih _ _).mpr (k s t a b c).2⟩⟩⟩

private theorem play_eq (σ : SR.Pos → Nat × Nat) (π : Nat → Nat × Nat) (t : Nat) :
    play (fun E₁ E₂ => σ ⟨E₁, E₂⟩) π t = ((SR.run σ π t).A, (SR.run σ π t).B) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [play, ih]; rfl

private theorem holds_of_draws {σ : SR.Pos → Nat × Nat} (h : SR.Draws σ) :
    Holds (fun E₁ E₂ => σ ⟨E₁, E₂⟩) := by
  intro π T a b
  simp only [play_eq] at a b ⊢
  exact h π T a b

/-- Theorem 1(i): on the infinite complete graph Player 2 has a strategy under
which Player 1 never completes the target first. -/
theorem infinite_board : ∃ σ, Holds σ :=
  let ⟨_, h⟩ := SR.infinite_draw
  ⟨_, holds_of_draws h⟩

/-- Theorem 1(ii): if Player 1 can force the target within `N` moves on the
complete graph with `n` vertices, then `n ≤ 4N`. -/
theorem finite_board (N n : Nat) (h : Wins (· < n) N none none) : n ≤ 4*N :=
  Nat.le_of_not_lt fun k => SR.winning_time_unbounded N n k ((wins_iff _ _ _ _).mp h)

/-- info: 'Challenge.infinite_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infinite_board

/-- info: 'Challenge.finite_board' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_board

end Challenge
