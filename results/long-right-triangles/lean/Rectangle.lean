
import Std
open Lean.Grind Std
namespace TriangleRectangle

abbrev Color := Fin 3

def occurs (x a b c : Color) : Nat :=
  (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)

def pair (x y a b : Color) : Nat := if x = a ∧ y = b then 1 else 0

-- The two full corners each agree with exactly one other corner.
theorem rectangle : ∀ a b c d : Color,
    occurs a b c d = 1 → occurs b a c d = 1 →
    c ≠ 0 → d ≠ 1 →
    ((a = 2 → (c = 1 ↔ b ≠ 0)) ∧
     (pair c d 2 2 + pair a b 0 2 + pair a b 1 2 =
       pair a c 0 2 + pair a d 1 2) ∧
     (a ≠ b → a = 1 ∨ b = 1 → c = 1)) := by
  decide +kernel

theorem three : ∀ a b c d : Color,
    occurs a b c d = 1 → occurs b a c d = 1 → occurs c a b d = 1 →
    occurs d a b c = 1 ∧ occurs a b c d = 1 ∧
      ((if a = b then 1 else 0 : Nat) + (if b = c then 1 else 0) +
         (if c = a then 1 else 0) = 1) := by
  decide +kernel

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem cancel {a b : R} (ha : 0 < a) (h : a*b=0) : b = 0 := by
  by_cases g : 0 < b
  · have := OrderedRing.mul_pos ha g
    grind
  by_cases k : b < 0
  · have := OrderedRing.mul_neg_of_pos_of_neg ha k
    grind
  grind

-- p=(u,w,v), C=(0,1-w,w), D=(1-u,0,u)
theorem twoFull (u w v : R) (hu : 0 < u) (hv : 0 < v)
    (sum : u+w+v=1) (one : v*(1-w) = v*(1-u))
    (two : w*u + u*v + w*v = u*w + w*u) :
    5*u = 2 ∧ 5*w = 2 ∧ 5*v = 1 ∧ (1-w)*(1-w) < 2*w*(1-w) := by
  have : v * (u-w) = 0 := by grind
  have h : u = w := by have := cancel hv this; grind
  subst w
  have : u * (u-2*v) = 0 := by grind
  have : u = 2*v := by have := cancel hu this; grind
  have : 5*u = 2 := by grind
  have : (5*u-2)*(5*u-2) = 0 := by grind
  grind


theorem uniform (u w v : R) (sum : u+w+v=1)
    (pairs : 3*(u*u+w*w+v*v) = 1) : 3*u=1 ∧ 3*w=1 ∧ 3*v=1 := by
  have sq : ∀ x : R, 0 ≤ x*x := by
    intro x
    by_cases hp : 0 < x
    · have := OrderedRing.mul_pos hp hp; grind
    by_cases hn : x < 0
    · have := OrderedRing.mul_pos_of_neg_of_neg hn hn; grind
    have : x = 0 := by grind
    rw [this]; grind
  have z : ∀ x : R, x*x = 0 → x=0 := by
    intro x _
    by_cases hp : 0 < x
    · have := OrderedRing.mul_pos hp hp; grind
    by_cases hn : x < 0
    · have := OrderedRing.mul_pos_of_neg_of_neg hn hn; grind
    grind
  have sumsq : (u-w)*(u-w)+(w-v)*(w-v)+(v-u)*(v-u)=0 := by grind
  have := sq (u-w)
  have := sq (w-v)
  have := sq (v-u)
  have p := z (u-w) (by grind)
  have q := z (w-v) (by grind)
  grind

def pick (x : Bool) (u v : Color) := if x then v else u
def sign (i : Bool) : Int := if i then -1 else 1

-- The bit corresponding to the corner missing colour 0 is y.
theorem fair : ∀ x y z : Bool,
    1 + sign x * sign z - sign x * sign y - sign y * sign z =
      (if x = z ∧ x ≠ y then (4 : Int) else 0) ∧
    (∀ a : Color, occurs a (pick x 0 1) (pick y 1 2) (pick z 2 0) = 1 →
      x = z → x ≠ y → a = 0) := by
  decide +kernel

#print axioms rectangle
#print axioms three
#print axioms twoFull
#print axioms uniform
#print axioms fair
end TriangleRectangle
