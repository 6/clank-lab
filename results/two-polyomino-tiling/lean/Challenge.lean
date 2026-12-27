import Mathlib.Computability.Halting
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation

/-!
# The statements

Everything the two theorems say, written with Mathlib's definitions only.  A cell of the square grid is a pair of
integers, and a polyomino is given to an algorithm as a list of cells with natural coordinates.
-/

namespace TwoPolyominoes

/-- A symmetry of the square grid: a translation, after a quarter turn, a reflection or neither. -/
def GridSymmetry (g : ℤ × ℤ → ℤ × ℤ) : Prop :=
  ∃ e f u v : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧
    ((∀ x y, g (x, y) = (e * x + u, f * y + v)) ∨ (∀ x y, g (x, y) = (e * y + u, f * x + v)))

/-- `t` is a copy of `K`: moved, turned by quarter turns or reflected. -/
def IsCopy (K t : Set (ℤ × ℤ)) : Prop := ∃ g, GridSymmetry g ∧ t = g '' K

/-- Copies of `K` and `L` tile the plane: some family of copies covers every cell exactly once.  The family may
use any number of copies of each, also none. -/
def TileThePlane (K L : Set (ℤ × ℤ)) : Prop :=
  ∃ F : Set (Set (ℤ × ℤ)), (∀ t ∈ F, IsCopy K t ∨ IsCopy L t) ∧ ∀ c, ∃! t, t ∈ F ∧ c ∈ t

/-- The cells of a list. -/
def cells (P : List (ℕ × ℕ)) : Set (ℤ × ℤ) := {c | ∃ a ∈ P, c = ((a.1 : ℤ), (a.2 : ℤ))}

/-- Two cells share an edge. -/
def Adjacent (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨ (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1))

/-- A connected polyomino: at least one cell, and any two cells are joined by a path of cells in which each shares an
edge with the next. -/
def IsPolyomino (P : List (ℕ × ℕ)) : Prop :=
  P ≠ [] ∧ ∀ a ∈ P, ∀ b ∈ P, Relation.ReflTransGen (fun a b => b ∈ P ∧ Adjacent a b) a b

/-- The fixed polyomino: 14 cells in the shape of the letter I. -/
def letterI : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (2, 1), (2, 2), (2, 3), (2, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]

/-- No algorithm decides, for every connected polyomino `P`, whether copies of `P` and of the letter I tile the
plane. -/
def OneGiven : Prop :=
  ¬ ∃ d : List (ℕ × ℕ) → Bool, Computable d ∧
    ∀ P, IsPolyomino P → (d P = true ↔ TileThePlane (cells P) (cells letterI))

/-- No algorithm decides, for every two connected polyominoes, whether their copies tile the plane. -/
def BothGiven : Prop :=
  ¬ ∃ d : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable d ∧
    ∀ P Q, IsPolyomino P → IsPolyomino Q → (d (P, Q) = true ↔ TileThePlane (cells P) (cells Q))

end TwoPolyominoes
