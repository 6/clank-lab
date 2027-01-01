import SR.Bits
namespace SR
/-! The certificate check. Rows and columns are vertices; `A` is Player 1, `B` is Player 2. -/

/-- Why Player 2 doesn't lose after a move: `W` he can complete a copy, `D` Claim D, `T` Lemma T. -/
inductive Hint where
  | W (s t x y a b c d : Nat)
  | D (x y a b c : Nat)
  | T (x y a b : Nat)

/-- A listed position with Player 2 to move, his move `ij` (`j = k` means a new vertex), the reasons
above, and for the remaining Player 1 moves the next listed position with a renaming and its inverse. -/
structure ND where
  (k A B i j : Nat)
  hs : List Hint
  ex : List (Nat × Nat × Nat)

/-- vertices in both rows / in exactly one row and not blocked -/
def two (A i j : Nat) : Nat := row A i &&& row A j
def block (A B i j : Nat) : Nat := two A i j ||| (row B i ||| (row B j ||| ((1 <<< i) ||| (1 <<< j))))
def one (A B i j : Nat) : Nat :=
  let u := row A i ||| row A j
  u ^^^ (u &&& block A B i j)

/-- `li` is a Player 1 edge with three common neighbours -/
def hb (A l i : Nat) : Bool := bit A l i && has 3 (two A l i)

/-- no copy with base `ij` has 8 of its 9 edges in `A` and none in `B` -/
def ntc (N A B i j : Nat) : Bool :=
  !(has 3 (two A i j)) || (bit B i j || (!(has 4 (two A i j)) && (!(bit A i j) ||
    (one A B i j == 0 && allLt N fun l => (l == j || !(hb A l i)) && (l == i || !(hb A l j))))))

/-- no copy with base `ij` has 6 of its 9 edges in `A` and none in `B` -/
def fewc (A B i j : Nat) : Bool :=
  two A i j == 0 || (bit B i j || (!(has 3 (two A i j)) &&
    (cond (has 2 (two A i j)) (!(has (cond (bit A i j) 1 2) (one A B i j)))
      (!(bit A i j && has 3 (one A B i j))))))

def codDc (N A x : Nat) : Bool := allLt N fun w => !(bit A x w) || !(has 3 (two A x w))
def codTc (N A B x : Nat) : Bool :=
  allLt N fun w => w == x || (bit B x w || (two A x w == 0 || (!(has 2 (two A x w)) && !(bit A x w))))

def pairs (n : Nat) (f : Nat → Nat → Bool) : Bool := allLt n fun j => allLt j fun i => f i j

def edgesIn (B : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: l => bit B e.1 e.2 && edgesIn B l
def small (n : Nat) : List Nat → Bool
  | [] => true
  | a :: l => Nat.blt a n && small n l
def differ : List Nat → Bool
  | [] => true
  | a :: l => l.all (fun b => a != b) && differ l

/-- the part of a reason that doesn't depend on Player 1's next move -/
def hintOK (n A B : Nat) : Hint → Bool
  | .W s t x y a b c d => small n [s,t,x,y,a,b,c,d] && (s != t && (!(bit A s t) && (differ [x,y,a,b,c,d] &&
      edgesIn (addM B s t) [(x,y),(x,a),(y,a),(x,b),(y,b),(x,c),(y,c),(x,d),(y,d)])))
  | .D x y a b c => small n [x,y,a,b,c] && (differ [x,y] && (differ [a,b,c] &&
      edgesIn B [(x,y),(x,a),(y,a),(x,b),(y,b),(x,c),(y,c)]))
  | .T x y a b => small n [x,y,a,b] && (differ [x,y] && (differ [a,b] &&
      (edgesIn B [(x,y),(x,a),(y,a),(x,b),(y,b)] &&
      (allLt n (fun l => allLt n fun i => !(hb A l i)) && pairs n (fewc A B)))))

/-- the part that does: Player 1 has just claimed `uv`, giving `A` -/
def hintMove (N A B u v : Nat) : Hint → Bool
  | .W s t _ _ _ _ _ _ => !((u == s && v == t) || (u == t && v == s))
  | .D x _ _ _ _ => codDc N A x &&
      allLt N fun w => (w == u || ntc N A B u w) && (w == v || ntc N A B v w)
  | .T x _ _ _ => codTc N A B x &&
      allLt N fun w => (w == u || fewc A B u w) && (w == v || fewc A B v w)

def pim (P i : Nat) : Nat := (P >>> (4*i)) % 16

/-- renaming `P` (with inverse `R`) turns the listed position into the present one -/
def embed (N A B : Nat) (d : ND) (P R : Nat) : Bool :=
  Nat.beq d.k N && (allLt N (fun i => Nat.blt (pim P i) N && (Nat.blt (pim R i) N &&
      (Nat.beq (pim R (pim P i)) i && Nat.beq (pim P (pim R i)) i))) &&
    allLt N (fun i => allLt N fun j =>
      (bit d.A i j == bit A (pim P i) (pim P j)) && (!(bit d.B i j) || bit B (pim P i) (pim P j))))

def anyEx (get : Nat → ND) (M N A B : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (t,P,R) :: l => (Nat.blt t M && embed N A B (get t) P R) || anyEx get M N A B l

/-- Player 1's move `uv` is answered -/
def ok (get : Nat → ND) (M : Nat) (d : ND) (N A B u v : Nat) : Bool :=
  d.hs.any (hintMove N (addM A u v) B u v) || anyEx get M N (addM A u v) B d.ex

/-- matrix `X` lives on vertices below `k` -/
def supp (k X : Nat) : Bool := Nat.blt X (1 <<< (16*k)) && allLt k fun i => Nat.blt (row X i) (1 <<< k)

def checkNode (get : Nat → ND) (M : Nat) (d : ND) : Bool :=
  let n := cond (Nat.beq d.j d.k) (d.k+1) d.k
  let A := d.A
  let B := addM d.B d.i d.j
  let ks := fun (f : Nat → Nat → Bool) => allLt n fun l => allLt n fun i => !(hb A l i) || f l i
  supp d.k A && (supp d.k d.B && (allLt d.k (fun i => (row A i ||| row d.B i) != 0) &&
  (Nat.ble n 14 && (Nat.blt d.i d.k && (Nat.ble d.j d.k && (d.i != d.j && (!(bit A d.i d.j) &&
  (pairs n (ntc n A B) && (d.hs.all (hintOK n A B) &&
  -- both ends present
  (pairs n (fun u v => bit A u v || (bit B u v || ok get M d n A B u v)) &&
  -- one end outside, untouched by Player 1
  (allLt n (fun u => anyLt n (fun l => hb A l u) || ok get M d (n+1) A B u n) &&
  (ok get M d (n+2) A B n (n+1) &&
  -- outside vertices already joined to `i` by Player 1 and to `l` by Player 2
  ks (fun l i =>
    allLt n (fun u => u == l || (u == i || ok get M d (n+1) (addM A i n) (addM B l n) u n)) &&
    (ok get M d (n+2) (addM A i n) (addM B l n) n (n+1) &&
    ks (fun l' i' => ok get M d (n+2) (addM (addM A i n) i' (n+1)) (addM (addM B l n) l' (n+1)) n (n+1))))))))))))))))

/-- positions as a binary tree -/
inductive Tr where
  | l (d : ND)
  | n (a b : Tr)
def Tr.get : Tr → Nat → ND
  | .l d, _ => d
  | .n a b, t => cond (Nat.beq (t % 2) 0) (a.get (t / 2)) (b.get (t / 2))

def checkFrom (T : Tr) (M lo n : Nat) : Bool := allLt n fun i => checkNode T.get M (T.get (lo+i))
end SR
