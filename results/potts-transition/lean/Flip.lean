import Route
namespace Potts
def flipVec {d : Nat} (i : Fin d) (b : Fin d → Bool) : Fin d → Bool :=
  fun j => if j = i then !(b j) else b j
open scoped Classical
noncomputable def flipBond {d q : Nat} (N : Nat) (x : V d) (i : Fin d) (f : State d q) : State d q :=
  fun y => ((f y).1, if wrap N y = x then flipVec i (f y).2 else (f y).2)
end Potts
