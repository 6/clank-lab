import TrianglePacking.Checker
import TrianglePacking.Data
/-! Builds the layers from their data. Nothing about this file has to be proved: the checker tests the resulting list. -/
namespace TrianglePacking

def unit : Int := 500_000_000_000

def parse (s : String) : List Pt :=
  let rec pairs : List Int → List Pt
    | a :: b :: l => (a, b) :: pairs l
    | _ => []
  pairs ((s.splitOn " ").map fun w => w.toInt!)

/-- pairs of an upright and an inverted triangle, from the left corner; returns also the total move -/
def ends (R : Nat) (l : List Pt) : Array Pt × Int := Id.run do
  let U := 2 * unit
  let mut P : Array Pt := #[]
  let mut X : Int := 0
  let mut b : Int := 0
  for (a, h) in l do
    for r in [0:R] do
      for i in [0:R + 1] do
        let p := (b + i) * U + X
        P := P.push (if i < R - r then (p, r * unit) else (p - a - h, r * unit + h))
    X := X - 2 * a
    b := b + R + 1
  return (P, X)

namespace Spec

def F (s : Spec) : Int := s.E * 5000000

/-- triangles at both ends, the core, ten flat columns before the core, and flat columns after it -/
def layer (s : Spec) : List Pt := Id.run do
  let U := 2 * unit
  let side : Int := (s.M - 1) * U + 2 * s.F
  let t := parse s.teeth
  let (l, xl) := ends s.R (t.take s.A)
  let (r, xr) := ends s.R (t.take s.B)
  let core := parse s.core
  let mut P := l ++ r.map (fun a => (side - a.1 - 2 * a.2, a.2)) ++ core.toArray
  let a0 := s.A * (s.R + 1)
  let b0 := s.B * (s.R + 1)
  for r in [0:s.R] do
    for i in [a0:a0 + 10] do
      P := P.push (i * U + xl, r * unit)
  for r in [0:s.R] do
    for i in [b0:s.M + 1 - r - (a0 + 10) - s.C] do
      P := P.push (side - ((i : Nat) * U + xr) - 2 * (r * unit), r * unit)
  return P.toList.mergeSort fun a b => a.1 + a.2 ≤ b.1 + b.2

def ok (s : Spec) : Bool := check unit s.M s.R s.F s.c s.N s.layer

end Spec
end TrianglePacking
