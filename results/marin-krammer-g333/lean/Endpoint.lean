import Std
/- Internal endpoint, stated at the generic orbit model via its word map.
   'image' is equality with I on a signed word in the model.
   'trivial' is equality with 1 in the Corran–Picantin presentation.
   These arguments must be instantiated, not postulated. -/
namespace Marin
abbrev Word := List (Fin 4 × Bool)
def Claim (image trivial : Word → Prop) : Prop :=
  ∀ w, image w → trivial w

abbrev Series := Nat → Int
abbrev Row := Series × Series × Series × Series
def shift (x : Series) : Series
  | 0 => 0
  | n+1 => x n
def seed : Row := (shift (fun n => if n = 0 then 1 else 0),
  shift (fun n => if n = 0 then 1 else 0),
  shift (fun n => if n = 0 then 1 else 0),
  fun n => match n with | 0 => 1 | 1 => 2 | 2 => -1 | 3 => 1 | _ => 0)
def rot (p : Row) : Row := (p.2.1, p.2.2.1, p.1, p.2.2.2)
def stepA (p : Row) : Row :=
  let (x,y,z,t) := p
  let s := fun i => x i + y i + z i
  (x,y,z,fun i => s i - shift s i + shift (shift t) i)
def stepB (p : Row) : Row :=
  let (x,y,z,t) := p
  (shift t,shift z,x,fun i => x i - shift x i + shift (shift x) i -
      shift y i + z i + shift t i)
inductive Reach : Row → Prop
  | start : Reach seed
  | turn {p} : Reach p → Reach (rot p)
  | A {p} : Reach p → Reach (stepA p)
  | B {p} : Reach p → Reach (stepB p)
def Pos (x : Series) : Prop := ∃ n, 0 < x n ∧ ∀ i, i < n → x i = 0
def Positive : Prop := ∀ p, Reach p →
  Pos p.1 ∧ Pos p.2.1 ∧ Pos p.2.2.1 ∧ Pos p.2.2.2
end Marin
