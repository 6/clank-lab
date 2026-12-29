/-! Exact checks for the single example, with (x,q√3) in units of 10⁻¹².
The bottom nine rows need no stretch test. The first lifted row has
q = Q and x congruent to Q modulo U. Check both nearest sites on that
infinite row. All higher rows are already far enough vertically. -/
namespace TrianglePacking.Single

abbrev C := Nat × Nat
def U : Nat := 1000000000000
def Q : Nat := 4589217635000
def sqDist (x y : Nat) := (x-y + (y-x)) * (x-y + (y-x))
def good (x y : Nat) : Bool :=
  let r := (x + 410_782_365_000) % U
  decide (y ≤ x) && decide (x+y ≤ 1439178435270000) && decide (y ≤ 4100000000000) &&
  decide (U*U ≤ r*r + 3*(Q-y)*(Q-y)) &&
  decide (U*U ≤ (U-r)*(U-r) + 3*(Q-y)*(Q-y))
def far (a : C) : List C → Bool
  | [] => true
  | b :: t => if a.1 + U ≤ b.1 then true else
      decide (U*U ≤ (b.1-a.1)*(b.1-a.1) + 3*sqDist a.2 b.2) && far a t
def test : List C → Bool
  | [] => true
  | [a] => good a.1 a.2
  | a :: b :: l => decide (a.1 ≤ b.1) && good a.1 a.2 && far a (b::l) && test (b::l)

end TrianglePacking.Single
