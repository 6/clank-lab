import Projection
import Reduction

/-!
Calculate the cofactor at t = -x. Every B = σ₂⁻¹ multiplies the
entire column by an additional x to clear denominators. There are
three B's, so the cofactor gets an additional factor of x^9.
The bridge from this matrix recipe to the invariant is by hand.
-/
namespace Knot
open Swaps
abbrev Word := List Int
abbrev Poly := List Int
abbrev Col := Poly × Poly × Poly × Poly

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: add p q

def sub (p q : Poly) := add p (q.map Neg.neg)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => add (q.map (a * ·)) (0 :: mul p q)

def shift (p : Poly) : Poly := 0 :: p

def step (v : Col) (g : Int) : Col :=
  let (a,b,c,d) := v
  if g == 1 then (add a (shift (sub a b)), a, c, d)
  else if g == 3 then (a, b, add c (shift (sub c d)), c)
  else (shift a, shift c, add (shift c) (sub c b), shift d)

def scaled (w : Word) : Poly :=
  let (_,a,d,g) := w.foldl step ([],[1],[],[])
  let (_,b,e,h) := w.foldl step ([],[],[1],[])
  let (_,c,f,i) := w.foldl step ([],[],[],[1])
  let x3 := [0,0,0,1]
  -- Work with M - x³I here, so the final sign changes too.
  let a := sub a x3
  let e := sub e x3
  let i := sub i x3
  let det := add (mul a (sub (mul e i) (mul f h)))
    (add (mul b (sub (mul f g) (mul d i))) (mul c (sub (mul d h) (mul e g))))
  (det.reverse.dropWhile (· == 0)).reverse

def computed (w : Word) : Coeffs := (scaled w).drop 6

abbrev Gap := Fin 3
abbrev Choice := Gap × Bool × Bool

def gaps : List Gap := [0,1,2]
def size (j : Gap) := if j == 2 then 3 else 2
def dest (s : Choice) : Gap := s.1 + (if s.2.2 then 1 else 2)
def exponent (s : Choice) (right : Bool) (j : Gap) : Nat :=
  if s.2.1 != right then size j
  else if s.1 == j then 0
  else if dest s == j then size j + size s.1
  else size j

def render (e : Bool → Gap → Nat) : Word := gaps.flatMap fun j =>
  List.replicate (e false j) 1 ++ List.replicate (e true j) 3 ++ [-2]

def changed (s : Choice) := render (exponent s)
def prediction (s : Choice) : Coeffs :=
  if s.1 == 2 then third else if dest s == 2 then first else second

def regular (w : Word) : Bool :=
  w.count (-2) == 3 && w.length == 17 && w.all (fun g => g == 1 || g == 3 || g == -2)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem base : braid = render (fun _ => size) ∧ regular braid = true ∧
    scaled braid = List.replicate 6 0 ++ original := by decide +kernel

theorem products : ∀ s : Choice, regular (changed s) = true ∧
    scaled (changed s) = List.replicate 6 0 ++ prediction s := by
  rintro ⟨a,b,c⟩
  revert a b c
  decide +kernel

theorem images (s : Choice) : computed (changed s) ∈ choices := by
  rw [computed, (products s).2]
  change prediction s ∈ choices
  unfold prediction
  split
  · simp [choices]
  · split <;> simp [choices]

end Knot
