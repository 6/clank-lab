-- The colorings printed in Table 1 of the paper.
import SubcubicPacking.PatchTable

namespace SubcubicPacking.Patch

/-- The 26 rows of Table 1, as printed: the colors of `p i` and `w i` for each subdivided link, and the
colors of the vertices `1,2,3,4,12,34,13,24,14,23`. -/
def printed : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
  ([(0,1)], [3,0,2,5,2,3,0,1,0,4]),
  ([(1,0)], [2,4,5,0,0,2,0,1,3,0]),
  ([(0,1),(0,1)], [3,0,0,2,2,3,4,5,0,1]),
  ([(0,1),(0,2)], [3,0,0,1,2,3,1,4,0,5]),
  ([(0,1),(1,0)], [3,4,2,5,2,3,0,0,0,1]),
  ([(0,1),(2,0)], [3,0,1,5,2,3,0,1,0,4]),
  ([(1,0),(1,0)], [2,3,4,5,0,0,0,0,0,1]),
  ([(1,0),(2,0)], [3,4,5,0,0,2,0,3,1,0]),
  ([(0,1),(0,1),(1,0)], [3,4,5,2,2,3,4,5,0,0]),
  ([(0,1),(0,1),(2,0)], [1,3,5,4,2,3,4,5,0,0]),
  ([(0,1),(0,2),(1,0)], [3,5,4,2,2,3,1,4,0,0]),
  ([(0,1),(0,2),(3,0)], [4,1,2,5,2,3,1,4,0,0]),
  ([(0,1),(1,0),(1,0)], [3,4,2,5,2,3,0,0,0,0]),
  ([(0,1),(1,0),(2,0)], [3,0,4,5,2,3,0,4,0,1]),
  ([(0,1),(2,0),(2,0)], [1,3,4,5,2,3,0,0,0,0]),
  ([(0,1),(2,0),(3,0)], [1,0,5,4,2,3,0,1,0,4]),
  ([(1,0),(1,0),(1,0)], [2,3,4,5,0,0,0,0,0,0]),
  ([(1,0),(1,0),(2,0)], [3,4,5,0,0,2,0,3,1,0]),
  ([(1,0),(2,0),(3,0)], [5,4,0,0,0,2,1,3,4,5]),
  ([(1,2),(0,1),(0,1)], [3,2,4,5,0,0,2,3,4,5]),
  ([(1,2),(0,1),(0,2)], [3,2,5,4,0,0,2,3,1,4]),
  ([(1,2),(0,1),(0,3)], [3,2,5,4,0,0,2,3,1,4]),
  ([(1,2),(0,2),(0,2)], [2,4,3,5,0,0,1,3,4,5]),
  ([(1,2),(0,2),(0,3)], [3,2,5,4,0,0,1,3,2,4]),
  ([(1,2),(0,3),(0,3)], [2,3,4,5,0,0,1,2,4,5]),
  ([(1,2),(0,3),(0,4)], [2,3,4,5,0,0,1,2,3,5])]

/-- The colors of the vertices `p i` in a row. -/
def ports (r : List (Fin 6 × Fin 6)) (l : L) : Fin 6 := (r.getD l.val (0,0)).1
/-- The colors of the vertices `w i` in a row. -/
def thirds (r : List (Fin 6 × Fin 6)) (l : L) : Fin 6 := (r.getD l.val (0,0)).2

/-- The color of the vertex `i` in a row. -/
def color (c : List (Fin 6)) (i : Fin 10) : Fin 6 := c.getD i.val 0

theorem printed_edge : ∀ r ∈ printed, ∀ i j, inside r.1.length i j = true → color r.2 i ≠ color r.2 j := by
  decide +kernel
theorem printed_walk : ∀ r ∈ printed, ∀ i k, inside r.1.length i k = true → ∀ j, i ≠ j →
    inside r.1.length j k = true → color r.2 i = color r.2 j → color r.2 i = 0 := by decide +kernel
theorem printed_port : ∀ r ∈ printed, ∀ l : L, l.val < r.1.length → ∀ i, onLink i l = true →
    color r.2 i ≠ ports r.1 l ∧ (color r.2 i = thirds r.1 l → color r.2 i = 0) := by decide +kernel
theorem printed_center : ∀ r ∈ printed, ∀ l : L, l.val < r.1.length → ∀ i : Fin 10, i.val < 4 →
    color r.2 i = ports r.1 l → color r.2 i = 0 := by decide +kernel
theorem printed_pair : ∀ r ∈ printed, ∀ l : L, l.val < r.1.length → ∀ i, onLink i l = true →
    ∀ j, onLink j l = true → i ≠ j → color r.2 i = color r.2 j → color r.2 i = 0 := by decide +kernel

/-- Each printed coloring fits the printed colors of the subdivided links. -/
theorem printed_fits (r : List (Fin 6 × Fin 6) × List (Fin 6)) (m : r ∈ printed) :
    Fits r.1.length (ports r.1) (thirds r.1) (color r.2) :=
  ⟨printed_edge r m,printed_walk r m,printed_port r m,printed_center r m,printed_pair r m⟩

/-- Each row has one to three links and ten colors. -/
theorem printed_sizes : ∀ r ∈ printed, (1 ≤ r.1.length ∧ r.1.length ≤ 3) ∧ r.2.length = 10 := by decide +kernel

/-! Every pattern that occurs is printed, up to the names of the positive colors and the order of the links. -/

/-- The position of `c` among the colors seen so far, counted from 1, and the colors seen after it. -/
def look (c : Fin 6) : List (Fin 6) → Nat → Nat × List (Fin 6)
  | [], n => (n,[c])
  | a :: l, n => if a = c then (n,a :: l) else let r := look c l (n+1); (r.1,a :: r.2)
/-- The colors with the positive ones numbered in the order in which they appear. -/
def number : List (Fin 6) → List (Fin 6) → List Nat
  | [], _ => []
  | c :: l, seen => if c = 0 then 0 :: number l seen else let r := look c seen 1; r.1 :: number l r.2
def flat (r : List (Fin 6 × Fin 6)) : List Nat := number (r.flatMap fun x => [x.1,x.2]) []
/-- With the links in this order, the pattern is printed. -/
def isRow (r : List (Fin 6 × Fin 6)) : Bool := printed.any fun x => flat r == flat x.1

/-- One of `p i` and `w i` is white and the other is positive. -/
def links : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0),(3,0),(4,0),(5,0)]
theorem mem_links : ∀ x : Fin 6 × Fin 6, x ∈ links ↔ (x.1 = 0 ∧ x.2 ≠ 0 ∨ x.1 ≠ 0 ∧ x.2 = 0) := by decide +kernel

theorem printed_one : ∀ x ∈ links, isRow [x] = true := by decide +kernel
theorem printed_two : ∀ x ∈ links, ∀ y ∈ links, isRow [x,y] = true ∨ isRow [y,x] = true := by decide +kernel
/-- Three subdivided links, where some `p i` is positive. -/
theorem printed_three : ∀ x ∈ links, ∀ y ∈ links, ∀ z ∈ links, x.1 ≠ 0 ∨ y.1 ≠ 0 ∨ z.1 ≠ 0 →
    (isRow [x,y,z] || isRow [x,z,y] || isRow [y,x,z] || isRow [y,z,x] || isRow [z,x,y] || isRow [z,y,x]) = true := by
  decide +kernel
/-- Three subdivided links with all `p i` white, after `p 1` got a positive color that is not on `w 1`. -/
theorem printed_changed : ∀ p w b c : Fin 6, p ≠ 0 → w ≠ 0 → p ≠ w → b ≠ 0 → c ≠ 0 →
    (isRow [(p,w),(0,b),(0,c)] || isRow [(p,w),(0,c),(0,b)]) = true := by decide +kernel

end SubcubicPacking.Patch
