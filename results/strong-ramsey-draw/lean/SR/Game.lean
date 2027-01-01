/-! The strong Ramsey game for `K₆ − K₄`: definitions. -/
namespace SR

/-- A set of edges on vertices `0, 1, 2, …`. -/
abbrev Gr := Nat → Nat → Bool

/-- Claim the edge `uv`. -/
def addE (A : Gr) (u v : Nat) : Gr :=
  fun a b => A a b || (a == u && b == v) || (a == v && b == u)

/-- Six different vertices. -/
def D6 (x y a b c d : Nat) : Prop :=
  x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- `A` contains `K₆ − K₄`: an edge `xy` with four common neighbours `a b c d`. -/
def HasG (A : Gr) : Prop :=
  ∃ x y a b c d, D6 x y a b c d ∧ A x y = true ∧
    A x a = true ∧ A y a = true ∧ A x b = true ∧ A y b = true ∧
    A x c = true ∧ A y c = true ∧ A x d = true ∧ A y d = true

/-- A position: Player 1's edges `A` and Player 2's edges `B`. -/
structure Pos where
  A : Gr
  B : Gr

/-- Nobody has claimed `uv`. -/
def Free (p : Pos) (u v : Nat) : Prop := u ≠ v ∧ p.A u v = false ∧ p.B u v = false

def start : Pos := ⟨fun _ _ => false, fun _ _ => false⟩

def play1 (p : Pos) (u v : Nat) : Pos := ⟨addE p.A u v, p.B⟩
def play2 (p : Pos) (u v : Nat) : Pos := ⟨p.A, addE p.B u v⟩

/-- `P1Wins V N p`: with Player 1 to move at `p` on the complete graph with vertex set `V`,
she can force owning `K₆ − K₄` before Player 2 does, within `N` of her own moves.
(If the board fills up with no copy, she hasn't won.) -/
def P1Wins (V : Nat → Prop) : Nat → Pos → Prop
  | 0, _ => False
  | N+1, p => ∃ u v, V u ∧ V v ∧ Free p u v ∧
      (HasG (addE p.A u v) ∨
        ((∃ s t, V s ∧ V t ∧ Free (play1 p u v) s t) ∧
         ∀ s t, V s → V t → Free (play1 p u v) s t →
          ¬ HasG (addE p.B s t) ∧ P1Wins V N (play2 (play1 p u v) s t)))

/-- The position before Player 1's move number `t` (from 0), when she plays the edges `π 0, π 1, …`
and Player 2 follows `σ`. -/
def run (σ : Pos → Nat × Nat) (π : Nat → Nat × Nat) : Nat → Pos
  | 0 => start
  | t+1 =>
    let h := play1 (run σ π t) (π t).1 (π t).2
    play2 h (σ h).1 (σ h).2

/-- `σ` is a drawing strategy for Player 2 on the infinite board: as long as Player 1 plays legally
and Player 2 hasn't already won, Player 1 has no `K₆ − K₄` and Player 2's answer is legal. -/
def Draws (σ : Pos → Nat × Nat) : Prop :=
  ∀ π T, (∀ t, t ≤ T → Free (run σ π t) (π t).1 (π t).2) →
    (∀ t, t ≤ T → ¬ HasG (run σ π t).B) →
    let h := play1 (run σ π T) (π T).1 (π T).2
    ¬ HasG h.A ∧ Free h (σ h).1 (σ h).2

end SR
