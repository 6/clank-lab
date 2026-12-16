import Endpoint
namespace Marin
/- false for atom, true for coatom. -/
abbrev Factor := Bool × Fin 9
def degree (x : Factor) : Nat := if x.1 then 2 else 1
def size : List Factor → Nat
  | [] => 0
  | a::l => degree a + size l
def Chain (ok : Factor → Factor → Prop) : Factor → List Factor → Prop
  | _, [] => True
  | x, y::l => ok x y ∧ Chain ok y l
def Legal (ok : Factor → Factor → Prop) : List Factor → Prop
  | [] => True
  | x::l => Chain ok x l
def Covers (ok : Factor → Factor → Prop) (normal : Word → Int → List Factor → Prop) : Prop :=
  ∀ w, ∃ j l, normal w j l ∧ Legal ok l
end Marin
