/-! Exact check of a layer of disk centers, on integers. A center `(p, q)` stands for the point
`((p + q) / (2V), q √3 / (2V))`, so `p` is its column number and squared distance is `d2 / (2V)²`. -/
namespace TrianglePacking

abbrev Pt := Int × Int

def d2 (a b : Pt) : Int :=
  (a.1 - b.1) * (a.1 - b.1) + 2 * ((a.1 - b.1) * (a.2 - b.2)) + 4 * ((a.2 - b.2) * (a.2 - b.2))

/-- `a` is at distance at least 1 from every point of a list sorted by `p + q`. -/
def far (V : Int) (a : Pt) : List Pt → Bool
  | [] => true
  | b :: l => if a.1 + a.2 + 2 * V ≤ b.1 + b.2 then true
      else decide (4 * (V * V) ≤ d2 a b) && far V a l

def sweep (V : Int) : List Pt → Bool
  | [] => true
  | a :: l => far V a l && sweep V l

def sortedB : List Pt → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 + a.2 ≤ b.1 + b.2) && sortedB (b :: l)

def latB (V M r F : Int) (a : Pt) : Bool :=
  [-1, 0, 1, 2].all fun j =>
    let i := a.1 / (2 * V) + j
    !(decide (0 ≤ i) && decide (i ≤ M - 1 - r)) || decide (4 * (V * V) ≤ d2 a (2 * V * i, r * V + F))

def pointB (V M R F : Int) (a : Pt) : Bool :=
  decide (0 ≤ a.2) && decide (0 ≤ a.1) && decide (a.1 + 2 * a.2 ≤ (M - 1) * (2 * V) + 2 * F) &&
  decide (a.2 < R * V + F) && latB V M R F a && latB V M (R + 1) F a

/-- the flat columns `c, …, c + 7` -/
def flats (V c : Int) (R : Nat) : List Pt :=
  (List.range 8).flatMap fun (i : Nat) => (List.range R).map fun (r : Nat) => (c + 2 * V * (i : Int), (r : Int) * V)

/-- `F` is half the excess, in units where a disk has diameter `2V`. -/
def check (V : Int) (M R : Nat) (F c : Int) (N : Nat) (l : List Pt) : Bool :=
  decide (0 < V) && decide (0 ≤ F) && decide (2 * F ≤ 2 * V) && decide (1 ≤ R) && decide (R + 2 ≤ M) &&
  decide (l.length = N) && sortedB l && sweep V l && l.all (pointB V M R F) &&
  (let f := l.filter fun a => decide (c - 2 * V < a.1) && decide (a.1 < c + 8 * (2 * V))
   f.all (fun a => (flats V c R).contains a) && (flats V c R).all fun a => f.contains a)

end TrianglePacking
