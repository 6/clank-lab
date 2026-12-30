
import Std
open Lean.Grind Std
namespace TriangleLadder

abbrev Row := Fin 3 × Fin 3

def hit (a b : Fin 3) : Nat := if a = b then 1 else 0
def cross (a b : Row) : Nat :=
  hit a.1 b.1 + hit a.1 b.2 + hit a.2 b.1 + hit a.2 b.2

def occ (a b c d : Fin 3) := hit a b + hit a c + hit a d
def ok (a b : Row) : Bool :=
  decide (occ a.1 a.2 b.1 b.2 = 1 ∧ occ a.2 a.1 b.1 b.2 = 1 ∧
          occ b.1 b.2 a.1 a.2 = 1 ∧ occ b.2 b.1 a.1 a.2 = 1)

set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

theorem grid : ∀ i j k l m n o p : Fin 3,
    let a := (i,j)
    let b := (k,l)
    let c := (m,n)
    let d := (o,p)
    ok a b → ok b c → ok c d →
    12 ≤ cross a b + cross a c + cross a d + cross b c +
      cross b d + cross c d + 11 * hit a.1 a.2 := by
  decide +kernel
#print axioms grid


variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
variable {Ω : Type}

structure Expectation (Ω R : Type) [CommRing R] [LE R] where
  E : (Ω → Nat) → R
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul11 : ∀ f, E (fun x => 11 * f x) = 11 * E f
  lower : ∀ f, (∀ x, 12 ≤ f x) → 12 ≤ E f

def equalPair (P : Expectation Ω R) (a b : Ω → Fin 3) : Prop :=
  3 * P.E (fun x => hit (a x) (b x)) = 1

def between (P : Expectation Ω R) (a b : Ω → Row) : Prop :=
  equalPair P (fun x => (a x).1) (fun x => (b x).1) ∧
  equalPair P (fun x => (a x).1) (fun x => (b x).2) ∧
  equalPair P (fun x => (a x).2) (fun x => (b x).1) ∧
  equalPair P (fun x => (a x).2) (fun x => (b x).2)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem count {P : Expectation Ω R} {a b : Ω → Row}
    (h : between P a b) : 3 * P.E (fun x => cross (a x) (b x)) = 4 := by
  simp only [cross, P.add]
  unfold between equalPair at h
  grind

theorem impossible (P : Expectation Ω R) (a b c d : Ω → Row)
    (rect : ∀ x, ok (a x) (b x) ∧ ok (b x) (c x) ∧ ok (c x) (d x))
    (h : equalPair P (fun x => (a x).1) (fun x => (a x).2))
    (ab : between P a b) (ac : between P a c) (ad : between P a d)
    (bc : between P b c) (bd : between P b d) (cd : between P c d) : False := by
  have low := P.lower (fun x => cross (a x) (b x) + cross (a x) (c x) +
      cross (a x) (d x) + cross (b x) (c x) + cross (b x) (d x) +
      cross (c x) (d x) + 11 * hit (a x).1 (a x).2)
    (fun x => grid _ _ _ _ _ _ _ _ (rect x).1 (rect x).2.1 (rect x).2.2)
  simp only [P.add, P.mul11] at low
  unfold equalPair at h
  have h1 := count ab
  have h2 := count ac
  have h3 := count ad
  have h4 := count bc
  have h5 := count bd
  have h6 := count cd
  grind
#print axioms impossible
end TriangleLadder
