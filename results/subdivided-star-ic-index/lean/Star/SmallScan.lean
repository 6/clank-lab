import Star.SmallPartial

namespace Spider

def occupied : List Arm → Nat
  | [] => 0
  | (a,b)::P => (if a = 0 then 2^b else armBits a b) ||| occupied P

def closes (t used : Nat) : List Arm → List (List Arm)
  | [] => []
  | (a,b)::P =>
    let later := (closes t used P).map ((a,b)::·)
    if a = 0 && (t-b == b || !(used.testBit (t-b))) then
      ((t-b,b)::P)::later
    else later

def smallLeaf (base n : Nat) (A : List Arm) (w : Nat) : Bool :=
  let up := sumBits A
  let off := outsideBits A
  let lo := max 1 (base+4-w)
  let hi := min (3*n+1) (base+3*n-w)
  (List.range' lo (hi+1-lo)).all fun c =>
    let mask := off ||| (up <<< c)
    let x := w+c
    (mask % 2^(x+1)) != 2^(x+1)-2

def openFloor (t : Nat) : List Arm → Nat
  | [] => min 13 t
  | (a,b)::P => if a = 0 then min (t-b) (openFloor t P) else openFloor t P

def bottomPossible (limit n t completedWeight remaining : Nat) (P D : List Arm) : Bool :=
  if P.length < n then true
  else
    let r := openFloor t P
    if r ≤ 1 then true
    else
      let mask := 1 <<< r
      let up := sumBits D
      let outside := occupied P
      let hi := min (3*n+1) (limit-completedWeight-remaining*t)
      (List.range' 1 hi).any fun c => (outside ||| (up <<< c)) % mask == mask-2

def smallChildren (base n t : Nat) (P : List Arm) : List (List Arm) :=
  let D := finished P
  let d := D.length
  let w := weight D
  let known := partialBits P
  let scale := 3^(n-P.length)
  if d = n || w+(n-d)*t ≥ base+3*n ||
      partialCount P * scale + 4 > bitWeight 65 known * scale + 3*n ||
      !(bottomPossible (base+3*n) n t w (n-d) P D) then []
  else
    let used := occupied P
    let edits := if used.testBit t then [] else
      let opened := if P.length < n then [(0,t)::P] else []
      opened ++ closes t used P
    if known.testBit t || (d+1 = n && w < t) then
      P::edits
    else edits

def lastOuter (n : Nat) (P : List Arm) : Option Nat :=
  if P.length = n && (finished P).length+1 = n then
    (P.find? fun p => p.1 == 0).map Prod.snd
  else none

def smallLast (base n t b : Nat) (D : List Arm) : Bool :=
  let w := weight D
  let lo := max (max t (b+1)) (base+4-w-(3*n+1))
  let hi := base+3*n-w-1
  (List.range' lo (hi+1-lo)).all fun s =>
    smallLeaf base n ((s-b,b)::D) (w+s)

def smallScan (base n : Nat) : Nat → Nat → List Arm → Bool
  | 0, _, P => if (finished P).length = n then smallLeaf base n P (weight P) else true
  | fuel+1, t, P =>
    if (finished P).length = n then smallLeaf base n P (weight P)
    else match lastOuter n P with
      | some b => smallLast base n t b (finished P)
      | none => (smallChildren base n t P).all (smallScan base n fuel (t+1))

end Spider
