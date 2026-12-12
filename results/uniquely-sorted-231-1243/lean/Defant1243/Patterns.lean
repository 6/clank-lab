import Mathlib.Data.List.Basic

namespace Defant1243

/-- Classical avoidance tests consider subsequences in their original order. -/
def avoids1243 (w : List Nat) : Prop :=
  ∀ a b c d : Nat, [a,b,c,d].Sublist w → ¬ (a < b ∧ b < d ∧ d < c)

def avoids132 (w : List Nat) : Prop :=
  ∀ a b c : Nat, [a,b,c].Sublist w → ¬ (a < c ∧ c < b)

end Defant1243
