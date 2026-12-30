import Eleven.Statement
import Rectangle.Cells

/-! All bounds are in ten-thousandths of a diameter. A trace supplies
two point indices, a direction and a gap per step. No square root, search
order, convergence test or rounding algorithm is trusted. -/
namespace Eleven

structure Interval where
  lo : ℕ
  hi : ℕ

structure Cell where
  x : Interval
  y : Interval

structure Row where
  l : ℕ
  a : ℕ
  v : ℕ
  w : ℕ

def Row.k (r : Row) := if 2*r.w = r.a then 6 else 4

def Row.cell (r : Row) (i : Fin 12) : Cell :=
  let c := i.val / r.k
  let j := i.val % r.k
  let u := r.a - r.w
  ⟨if c = 0 then ⟨0,r.w⟩
   else if c = 1 ∧ r.k = 4 then ⟨r.w,u⟩ else ⟨u,r.a⟩,
   ⟨j*r.v,(j+1)*r.v⟩⟩

abbrev State := I → Cell

def start (r : Row) (hole : Fin 12) : State :=
  fun i => r.cell (hole.succAbove i)

def span (p q : Interval) := max (p.hi-q.lo) (q.hi-p.lo)

def turn (v : Bool) (p : Cell) : Cell := if v then ⟨p.y,p.x⟩ else p

def legal (p q : Cell) (d : ℕ) : Bool :=
  decide (p.x.hi < q.x.lo + d ∧ span p.y q.y ^ 2 + d^2 ≤ 100000000)

def left (p q : Cell) (d : ℕ) : Cell :=
  ⟨⟨p.x.lo,min p.x.hi (q.x.hi-d)⟩,p.y⟩

def right (p q : Cell) (d : ℕ) : Cell :=
  ⟨⟨max q.x.lo (p.x.lo+d),q.x.hi⟩,q.y⟩

def update (b : State) (i j : I) (v : Bool) (d : ℕ) : State :=
  let p := turn v (b i)
  let q := turn v (b j)
  fun k => if k = i then turn v (left p q d)
    else if k = j then turn v (right p q d) else b k

def valid (b : State) (i j : I) (v : Bool) (d : ℕ) : Bool :=
  decide (i ≠ j) && legal (turn v (b i)) (turn v (b j)) d

def ix (n : ℕ) : I := ⟨n%11, Nat.mod_lt _ (by decide)⟩

def run (done : State → Bool) : List ℕ → State → Bool
  | [], b => done b
  | n::ns, b =>
    let i := ix (n/22)
    let j := ix (n/2)
    let v := n%2 == 1
    let d := n/242
    valid b i j v d && run done ns (update b i j v d)

def clash (b : State) : Bool :=
  decide (∃ i, (b i).x.hi < (b i).x.lo ∨ (b i).y.hi < (b i).y.lo)

def close (b : State) : Bool :=
  decide ((∀ j : Fin 4, (b (outer false j)).x.hi ≤ 100 ∧
    17230 ≤ (b (outer true j)).x.lo) ∧
    (∀ j, 100 ≤ (b (mid j)).x.lo ∧ (b (mid j)).x.hi ≤ 17200) ∧
    (∀ s j, (b (outer s j.castSucc)).y.hi < (b (mid j)).y.lo ∧
      (b (mid j)).y.hi < (b (outer s j.succ)).y.lo))

def finish (r : Row) (h : Fin 12) : State → Bool :=
  if r.l = 17300 ∧ r.a = 17330 ∧ r.k*r.v ≤ 30032 ∧ (h = 5 ∨ h = 6)
  then close else clash

def check (r : Row) (h : Fin 12) (ns : List ℕ) :=
  run (finish r h) ns (start r h)

def Row.ok (r : Row) : Bool :=
  decide (2*r.w ≤ r.a ∧ 1092820400 ≤ (10000+r.l)*(10000+r.k*r.v) ∧
    ∀ i, span (r.cell i).x (r.cell i).x ^ 2 +
      span (r.cell i).y (r.cell i).y ^ 2 < 100000000)

def chain : ℕ → List Row → Bool
  | t, [] => t == 23060
  | t, r::rs => (t == r.l) && r.ok && chain r.a rs

def Solved (r : Row) : Prop := ∀ h : Fin 12, ∃ ns, check r h ns = true

end Eleven
