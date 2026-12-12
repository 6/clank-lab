import Defant231
import Mathlib.RingTheory.PowerSeries.Basic

namespace Defant4321
open Unique231 Unique231.Defant
open scoped BigOperators

def boundedDecrease (d : Nat) (w : List Nat) : Prop :=
  ∀ v : List Nat, List.Sublist v w → v.Pairwise (· > ·) → v.length ≤ d

def avoids4321 (w : List Nat) : Prop :=
  ¬ ∃ a b c d : Nat, List.Sublist [a,b,c,d] w ∧ d < c ∧ c < b ∧ b < a

noncomputable def physical (n : Nat) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => avoids231 (word p) ∧ avoids4321 (word p) ∧
    ∃! q : Equiv.Perm (Fin n), west (word q) = word p

def a056010 (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    2 * a056010 (k + 1) +
      ∑ i : Fin (k + 1), a056010 i.val * a056010 (k - i.val)
termination_by n
decreasing_by
  all_goals omega

def Claim : Prop :=
  ∀ k : Nat, (physical (2*k+1)).card = a056010 k

noncomputable def wordsAt (d n h : Nat) : Finset (List Nat) := by
  classical
  exact (language n).filter fun w => boundedDecrease d w ∧ stackHeight w = some h

structure Inputs : Prop where
  physicalBridge : ∀ k : Nat, (physical (2*k+1)).card = (wordsAt 3 (2*k+1) 1).card
  extract : ∀ k : Nat, (wordsAt 3 (2*k+1) 1).card = a056010 k

theorem main_of_inputs (inputs : Inputs) : Claim :=
  fun k => (inputs.physicalBridge k).trans (inputs.extract k)


end Defant4321
