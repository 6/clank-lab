import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Petal

/-! Statements of the written results in coordinates on the span of the set.
The final section checks the theorem proved in Lean and its binary instance. -/
namespace HalfFactorialRank

abbrev Space (p r : ℕ) := Fin r → ZMod p

def Spanning {p r : ℕ} (S : Set (Space p r)) : Prop :=
  Submodule.span (ZMod p) S = ⊤

def Connected {p r : ℕ} (S : Set (Space p r)) : Prop :=
  S.Nonempty ∧ ∀ A B : Set (Space p r), A.Nonempty → B.Nonempty →
    Disjoint A B → A ∪ B = S →
    ¬ Disjoint (Submodule.span (ZMod p) A) (Submodule.span (ZMod p) B)

def AtomOver {p r : ℕ} (S : Set (Space p r)) (w : Multiset (Space p r)) : Prop :=
  (∀ a ∈ w, a ∈ S) ∧ w ≠ 0 ∧ w.sum = 0 ∧
    ∀ u ≤ w, u.sum = 0 → u = 0 ∨ u = w

def HalfFactorial {p r : ℕ} (S : Set (Space p r)) : Prop :=
  ∀ F G : Multiset (Multiset (Space p r)),
    (∀ w ∈ F, AtomOver S w) → (∀ w ∈ G, AtomOver S w) →
    F.sum = G.sum → F.card = G.card

def rankBound (p : ℕ) : ℕ :=
  let b := 2 * p - 2
  let k := p ^ b
  let h := (p - 1) * (k - 1) + 1
  let L := p ^ (h * b) + h + 2
  b * k.factorial * (L - 1) ^ k

/-- The uniform bound, written in a basis of the span. This is a proposition
stated here for comparison with the paper. Its proof is in the paper. -/
def UniformBound : Prop :=
  ∀ p, Nat.Prime p → ∀ r (S : Set (Space p r)), Spanning S → Connected S →
    (∀ w, AtomOver S w → w.card < 2 * p) → r ≤ rankBound p

/-- Unbounded ranks with largest atom length exactly twice the prime. -/
def Sharpness : Prop :=
  ∀ p, Nat.Prime p → ∀ N : ℕ, ∃ r ≥ N, ∃ S : Set (Space p r),
    Spanning S ∧ Connected S ∧ (∀ w, AtomOver S w → w.card ≤ 2 * p) ∧
    ∃ w, AtomOver S w ∧ w.card = 2 * p

/-- Schmid's existence conjecture, for the ordinary factorization lengths. -/
def SchmidConjecture : Prop :=
  ∀ p, Nat.Prime p → ∃ R : ℕ, ∀ r (S : Set (Space p r)),
    Spanning S → Connected S → HalfFactorial S → r ≤ R

end HalfFactorialRank

-- The proved implication takes occurrence lists and their additive maps.
open Petals in
example {A Q : Type} {M : Addition A} {N : Addition Q} {x : A} {p : Nat}
    (ord : ExactOrder M x p) (bs : List (Block M N)) (count : bs.length = p)
    (independent : bs.Pairwise Separated) (common : ∀ b ∈ bs, M.sum b.letters = x)
    (outside : ∀ b ∈ bs, ∀ a ∈ b.letters, b.proj.apply a ≠ N.zero) :
    Atom M (word bs) ∧ 2 * p ≤ (word bs).length :=
  petal_atom ord bs count independent common outside

/-- info: 'Petals.block_selection' does not depend on any axioms -/
#guard_msgs in #print axioms Petals.block_selection
/-- info: 'Petals.select_whole_blocks' does not depend on any axioms -/
#guard_msgs in #print axioms Petals.select_whole_blocks
/-- info: 'Petals.zero_selection' does not depend on any axioms -/
#guard_msgs in #print axioms Petals.zero_selection
/-- info: 'Petals.petal_atom' does not depend on any axioms -/
#guard_msgs in #print axioms Petals.petal_atom
/-- info: 'Petals.BinaryExample.two_petals' does not depend on any axioms -/
#guard_msgs in #print axioms Petals.BinaryExample.two_petals
