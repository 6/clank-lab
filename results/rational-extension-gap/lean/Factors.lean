import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace FieldGap

variable {F I J K : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The displayed inner index set counts inequalities, including unused ones. -/
structure Factor (A : I → J → F) (s : Finset K) where
  left : I → K → F
  right : K → J → F
  left_nn : ∀ i k, 0 ≤ left i k
  right_nn : ∀ k j, 0 ≤ right k j
  eval : ∀ i j, A i j = ∑ k ∈ s, left i k * right k j

def HasSize (A : I → J → F) (n : ℕ) : Prop :=
  ∃ (K : Type) (s : Finset K), s.card = n ∧ Nonempty (Factor A s)

def ExactRank (A : I → J → F) (n : ℕ) : Prop :=
  HasSize A n ∧ ∀ m, HasSize A m → n ≤ m

variable {A : I → J → F} {s : Finset K}

theorem Factor.term_zero (f : Factor A s) {i j k} (hk : k ∈ s) (h : A i j = 0) :
    f.left i k * f.right k j = 0 :=
  ((Finset.sum_eq_zero_iff_of_nonneg
    (fun l (_ : l ∈ s) => mul_nonneg (f.left_nn i l) (f.right_nn l j))).mp
    ((f.eval i j).symm.trans h)) k hk

theorem Factor.some_term (f : Factor A s) {i j} (h : A i j ≠ 0) :
    ∃ k ∈ s, f.left i k * f.right k j ≠ 0 :=
  Finset.exists_ne_zero_of_sum_ne_zero (fun e => h ((f.eval i j).trans e))

/-- Restrict a factorization to selected rows, columns and generators. -/
def Factor.restrict {I' J' : Type} (f : Factor A s) (row : I' → I) (col : J' → J)
    (t : Finset K) (sub : t ⊆ s)
    (hz : ∀ i j k, k ∈ s → k ∉ t → f.left (row i) k * f.right k (col j) = 0) :
    Factor (fun i j => A (row i) (col j)) t where
  left i k := f.left (row i) k
  right k j := f.right k (col j)
  left_nn i := f.left_nn (row i)
  right_nn k j := f.right_nn k (col j)
  eval i j := (f.eval _ _).trans (Finset.sum_subset sub (hz i j)).symm

theorem Factor.hasSize (f : Factor A s) : HasSize A s.card := ⟨_, s, rfl, ⟨f⟩⟩

/-- A finite positive fooling set forces distinct generators. -/
theorem fooling_bound {P : Type} [Fintype P] (row : P → I) (col : P → J)
    (diag : ∀ p, A (row p) (col p) ≠ 0)
    (cross : ∀ p q, p ≠ q → A (row p) (col q) = 0 ∨ A (row q) (col p) = 0)
    (f : Factor A s) : Fintype.card P ≤ s.card := by
  classical
  choose g mem term using fun p => f.some_term (diag p)
  let chosen (p : P) : ↥s := ⟨g p, mem p⟩
  have inj : Function.Injective chosen := by
    intro p q eq
    have e : g p = g q := congrArg Subtype.val eq
    by_contra h
    rcases cross p q h with a | a
    · have z := f.term_zero (mem p) a
      rcases mul_eq_zero.mp z with z | z
      · exact term p (by rw [z, zero_mul])
      · exact term q (by rw [← e, z, mul_zero])
    · have z := f.term_zero (mem p) a
      rcases mul_eq_zero.mp z with z | z
      · exact term q (by rw [← e, z, zero_mul])
      · exact term p (by rw [z, mul_zero])
  simpa using Fintype.card_le_of_injective chosen inj

end FieldGap
