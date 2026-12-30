import Burau

/-! Position circles, their cyclic runs, and all the labeled exchanges.
The test uses crossing labels, including distinct labels in a twist.
Position 0 is P. Choose the pair ending in the j-th run (wrapping at 0).
-/
namespace Knot
open Swaps
abbrev Pos := Fin 4
def pos := ([0,1,2,3] : List Pos)

def letter (v : Nat) := braid[v]?.getD 0
def touches (p : Pos) (v : Nat) :=
  let k := (letter v).natAbs
  k == p.val || k == p.val+1

def changeStrand (p : Nat) (g : Int) : Nat :=
  let k := g.natAbs
  if p == k then k-1 else if p+1 == k then k else p

def cycle4 : List Nat := List.range 4 |>.map (fun n =>
  Nat.repeat (fun p => braid.foldl changeStrand p) n 0)

def alternating := (List.range 4).all fun p =>
  (circuit (position p)).all fun e =>
    let overIn := fun v => ((letter v > 0) == ((letter v).natAbs == p+1))
    overIn e.1 == overIn e.2

def middle (i : Gap) : Nat := [4,9,16][i.val]?.getD 0

def run (r : Bool) (i : Gap) : List Nat :=
  let k := if r then 3 else 1
  (List.range (middle i)).filter fun v =>
    (i == 0 || middle (i-1) < v) && letter v == k

def blocks (p : Pos) : List (List Nat) :=
  if p == 0 || p == 3 then [position p.val]
  else gaps.flatMap fun i => [run (p == 2) i, [middle i]]

def side (b : List Nat) := decide (0 < letter (b.headD 0))
def canonical (p : Pos) : Bool :=
  let bs := blocks p
  bs.flatten == position p.val &&
  bs.all (fun b => !b.isEmpty && b.all (fun v => decide (0 < letter v) == side b)) &&
  (bs.length == 1 || (bs.zip (bs.drop 1 ++ bs.take 1)).all fun e => side e.1 != side e.2)

def complexity := (pos.map (fun p => (blocks p).length/2 - 1)).sum

def active (p : Pos) (j : Nat) := 4 ≤ (blocks p).length ∧ j < (blocks p).length

def exchange (p : Pos) (j : Nat) : List Nat :=
  let bs := blocks p
  let a := bs.rotateLeft ((j+bs.length-1) % bs.length)
  ((a[1]?.getD []) :: (a[0]?.getD []) :: a.drop 2).flatten

def swapCircuit (p : Pos) (j : Nat) (q : Pos) : List Nat :=
  if p == q then exchange p j else position q.val

def select (p : Pos) (j : Nat) : Choice :=
  (⟨(j/2)%3,by omega⟩, p == 2, j%2 == 1)

def part (s : Choice) (r : Bool) (i : Gap) :=
  let extra := run r s.1
  let old := run r i
  if r != s.2.1 then old
  else if i == s.1 then []
  else if i == dest s then (if s.2.2 then extra ++ old else old ++ extra)
  else old

def labels (s : Choice) :=
  gaps.flatMap fun i => part s false i ++ part s true i ++ [middle i]

def realizes (p : Pos) (j : Nat) : Bool :=
  let s := select p j
  let order := labels s
  order.map letter == changed s && (List.range 17).all (fun k => order.count k == 1) &&
    pos.all fun q =>
      let goal := swapCircuit p j q
      let actual := order.filter (touches q)
      actual.rotateLeft (actual.idxOf (goal.headD 0)) == goal

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem presentation : (List.range 4).all (fun k => cycle4.count k == 1) = true ∧ alternating = true ∧
    (∀ p, canonical p = true) ∧ complexity = 4 ∧
    pos.map (fun p => (blocks p).length) = [1,6,6,1] := by decide +kernel

theorem all_matches : ∀ p : Pos, ∀ j : Fin 6,
    (decide (4 ≤ (blocks p).length) && !realizes p j.val) = false := by decide +kernel

theorem covers {p : Pos} {j : Nat} (h : active p j) : realizes p j = true := by
  have bound : ∀ q : Pos, (blocks q).length ≤ 6 := by decide +kernel
  obtain ⟨large,small⟩ := h
  have t := all_matches p ⟨j,Nat.lt_of_lt_of_le small (bound p)⟩
  simpa [large] using t

end Knot
