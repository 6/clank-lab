import Defant231
import Defant1243.Patterns

namespace Defant1243

open Unique231.Defant

/-- The permutations counted in the question have a unique preimage
among all permutations of the same size under West's stack sort. -/
noncomputable def physical (n : Nat) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => avoids231 (word p) ∧ avoids1243 (word p) ∧
    ∃! q : Equiv.Perm (Fin n), west (word q) = word p

def Claim : Prop :=
  (physical 1).card = 1 ∧
    ∀ k : Nat, 1 ≤ k → (physical (2*k+1)).card = (2*k-1).choose k

end Defant1243
