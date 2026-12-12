import Defant1243.Challenge

/-! The counted finite set is defined in `Defant1243/Challenge.lean`.
It filters permutations of `Fin n` for classical 231 and 1243 avoidance
and a unique preimage under West stack sorting. -/

open Defant1243

example : Claim ↔ ((physical 1).card = 1 ∧
    ∀ k : Nat, 1 ≤ k → (physical (2 * k + 1)).card = (2 * k - 1).choose k) :=
  Iff.rfl
