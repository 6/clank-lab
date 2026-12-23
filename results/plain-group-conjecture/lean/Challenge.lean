import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.PushoutI
import Mathlib.Logic.Relation

/-! The definitions and statements. `Main.lean` proves `Answer`, `¬ Conjecture`
and `¬ WeightConjecture`. -/

namespace Challenge
open Monoid

/-- A finite list of rules `(l, r)`, each read `l → r`, on words over `α`. -/
abbrev Rules (α : Type) := List (FreeMonoid α × FreeMonoid α)

variable {α : Type}

/-- One rewriting step replaces a left side by its right side inside a word. -/
def Step (R : Rules α) (u v : FreeMonoid α) : Prop :=
  ∃ p q l r, (l, r) ∈ R ∧ u = p * l * q ∧ v = p * r * q

/-- Every rule strictly shortens. -/
def LengthReducing (R : Rules α) : Prop :=
  ∀ l r, (l, r) ∈ R → r.length < l.length

/-- Any two words reached from one word can be rewritten to a common word. -/
def Confluent (R : Rules α) : Prop :=
  ∀ u v w, Relation.ReflTransGen (Step R) u v → Relation.ReflTransGen (Step R) u w →
    ∃ z, Relation.ReflTransGen (Step R) v z ∧ Relation.ReflTransGen (Step R) w z

/-- The monoid of words modulo the rules is isomorphic to `G`. -/
def Presents (R : Rules α) (G : Type) [Group G] : Prop :=
  Nonempty (PresentedMonoid (fun u v => (u, v) ∈ R) ≃* G)

/-- A free product of finitely many finite groups and a free group of finite rank. -/
def IsPlain (G : Type) [Group G] : Prop :=
  ∃ (m n : ℕ) (H : Fin m → Type) (_ : ∀ i, Group (H i)), (∀ i, Finite (H i)) ∧
    Nonempty (G ≃* Coprod (CoprodI H) (FreeGroup (Fin n)))

/-- The conjecture of Madlener and Otto, for length-reducing systems. -/
def Conjecture : Prop :=
  ∀ (G : Type) [Group G],
    (∃ (α : Type) (_ : Finite α) (R : Rules α),
      LengthReducing R ∧ Confluent R ∧ Presents R G) ↔ IsPlain G

/-- For some positive integer weights of the letters, every rule lowers the total weight. -/
def WeightReducing (R : Rules α) : Prop :=
  ∃ weight : α → ℕ, (∀ a, 0 < weight a) ∧
    ∀ l r, (l, r) ∈ R → (r.toList.map weight).sum < (l.toList.map weight).sum

/-- A version for weight-reducing systems over any finite alphabet. This is not the statement
recorded by Diekert, Duncan and Miasnikov, whose alphabets are closed under inverses.
`Amalgam.lean` states the part of that one that is refuted. -/
def WeightConjecture : Prop :=
  ∀ (G : Type) [Group G],
    (∃ (α : Type) (_ : Finite α) (R : Rules α),
      WeightReducing R ∧ Confluent R ∧ Presents R G) ↔ IsPlain G

/-- The cyclic group of order four and the symmetric group on three points. -/
def Factor : Bool → Type
  | false => Multiplicative (ZMod 4)
  | true => Equiv.Perm (Fin 3)

instance : ∀ b, Group (Factor b)
  | false => inferInstanceAs (Group (Multiplicative (ZMod 4)))
  | true => inferInstanceAs (Group (Equiv.Perm (Fin 3)))

/-- The generator of the group of order two goes to the square of a generator. -/
def toCyclic : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) where
  toFun c := Multiplicative.ofAdd (2 * (c.toAdd.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

/-- The generator of the group of order two goes to a transposition. -/
def toSymmetric : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun c := Equiv.swap 0 1 ^ c.toAdd.val
  map_one' := by decide
  map_mul' := by decide

/-- The common subgroup of order two in the two factors. -/
def shared : ∀ b, Multiplicative (ZMod 2) →* Factor b
  | false => toCyclic
  | true => toSymmetric

/-- The free product of the amalgam `C₄ *_{C₂} S₃` with an infinite cyclic group. -/
abbrev Example : Type := Coprod (PushoutI shared) (Multiplicative ℤ)

/-- The five letters. -/
inductive Letter where
  | r | s | R | x | y
deriving DecidableEq

open Letter in
/-- The twelve rules. The first nine multiply powers of `r`, with `s = r²` and `R = r³`. -/
def rules : Rules Letter :=
  [([r, r], [s]), ([r, s], [R]), ([r, R], []),
   ([s, r], [R]), ([s, s], []), ([s, R], [r]),
   ([R, r], []), ([R, s], [r]), ([R, R], [s]),
   ([x, y, x, y], []), ([y, x, y, x], []), ([x, y, s, x, y], [s, x, y, s])]

/-- The rules strictly shorten, are confluent and present `Example`, which is not plain. -/
def Answer : Prop :=
  (∀ b, Function.Injective (shared b)) ∧
  LengthReducing rules ∧ Confluent rules ∧ Presents rules Example ∧ ¬ IsPlain Example

end Challenge
