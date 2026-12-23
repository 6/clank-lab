import EPattern.Defs

/-! The construction: a finite list of tests, the rows, and the two patterns. -/

namespace EPattern
open List

abbrev W := List (Fin 2)
/-- Structured variable names, coded by natural numbers at the end. -/
abbrev V := ℕ × ℕ × ℕ
abbrev Row := List (Fin 2 ⊕ V)

/-- Test symbols: a letter, or `1` followed by the unary variable `k`. -/
abbrev Sym := Fin 2 ⊕ ℕ
/-- Free context on the left, free context on the right, body. -/
abbrev Test := Bool × Bool × List Sym

def rep (c : Fin 2) (n : ℕ) : W := replicate n c
def lit (w : W) : List Sym := w.map Sum.inl
def ones (k : ℕ) : Sym := .inr k
def zs (n : ℕ) : List Sym := lit (rep 0 n)

/-- Value of a body when the unary variable `k` is `1 ^ ρ k`. -/
def evB (ρ : ℕ → ℕ) (b : List Sym) : W :=
  b.flatMap (Sum.elim (fun a => [a]) fun k => rep 1 (ρ k + 1))

def Matches (t : Test) (D : W) : Prop :=
  ∃ ρ X Y, D = X ++ evB ρ t.2.2 ++ Y ∧ (t.1 = false → X = []) ∧ (t.2.1 = false → Y = [])

/-! ### Tests

A `let` below only names a part that is used several times. With every definition written
out, the statements in `Paper.lean` are then short enough to print and read. -/

/-- Expressions for an old run, and pairs (old run, deviating new run). -/
abbrev Kind := List Sym × List (List Sym × List Sym)

def one : Sym := .inl 1
def zero : Sym := .inl 0
def kZero : Kind := ([one], [([one], [one, one])])
def kSame (v : ℕ) : Kind := ([ones v],
  [([ones 3, ones 4], [ones 3, zero]), ([ones 3], [ones 3, one])])
def kInc (v : ℕ) : Kind := ([ones v],
  [([ones 3], [ones 3, zero]), ([ones 3, ones 4], [ones 3, zero]), ([ones 3], [ones 3, one, one])])
def kDec (v : ℕ) : Kind := ([one, ones v],
  [([ones 3, one, ones 4], [ones 3, zero]), ([one, ones 3], [ones 3, one])])

/-- Kinds for both counters and the next address. -/
abbrev Branch := Kind × Kind × ℕ

def branches (q : ℕ) (i : Bool × Option ℕ) : List Branch :=
  match i with
  | (false, none) => [(kInc 0, kSame 1, q + 1)]
  | (true, none) => [(kSame 0, kInc 1, q + 1)]
  | (false, some j) => [(kZero, kSame 1, q + 1), (kDec 0, kSame 1, j)]
  | (true, some j) => [(kSame 0, kZero, q + 1), (kSame 0, kDec 1, j)]

/-- Zero-run code of an address when the program has `h` instructions. -/
def lab (h q : ℕ) : ℕ := min q h + 1

def full (b : List Sym) : Test := (true, true, b)

def pre (h q : ℕ) (o p : List Sym) : List Sym :=
  one :: (zs (q + 1) ++ (o ++ (zs (h + 2) ++ p)))

def branchTests (h q : ℕ) (b : Branch) : List Test :=
  let p := pre h q b.1.1 b.2.1.1
  let l := lab h b.2.2
  (range (min b.2.2 h)).map (fun i => full (p ++ (zs (i + 1) ++ [one]))) ++
  ([full (p ++ zs (l + 1))] ++
  (b.1.2.map (fun ow => full (pre h q ow.1 b.2.1.1 ++ (zs l ++ ow.2))) ++
  ((range (h + 1)).map (fun i =>
    full (p ++ (zs l ++ (ones 2 :: (zs (i + 1) ++ [one]))))) ++
  ([full (p ++ (zs l ++ (ones 2 :: zs (h + 3))))] ++
  b.2.1.2.map (fun ow =>
    full (pre h q b.1.1 ow.1 ++ (zs l ++ (ones 2 :: (zs (h + 2) ++ ow.2)))))))))

/-- Word coding a configuration: `0^q' 1^(a+1) 0^C 1^(b+1)`. -/
def cfg (h : ℕ) (c : Config) : W :=
  rep 0 (lab h c.1) ++ (rep 1 (c.2.1 + 1) ++ (rep 0 (h + 2) ++ rep 1 (c.2.2 + 1)))

/-- The forced beginning of a history. -/
def start (h : ℕ) (c : Config) : W := rep 0 (h + 4) ++ (1 :: (cfg h c ++ [0]))

def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

def instrTests (M : Machine) (q : ℕ) : List Test :=
  (M[q]?.toList.flatMap (branches q)).flatMap (branchTests M.length q)

def tests (M : Machine) (c : Config) : List Test :=
  let s := start M.length c
  [(true, false, [zero])] ++
  ((range s.length).map (fun n =>
    (false, true, lit (s.take n ++ [flip (s.getD n 0)]))) ++
  ((range s.length).map (fun n =>
    (true, false, lit (s.take (n + 1)))) ++
  ((range (M.length + 2)).map (fun i => (true, false, one :: (zs (i + 1) ++ [ones 0]))) ++
  (range M.length).flatMap (instrTests M))))

/-! ### Rows -/

def tk (a b c : ℕ) : Fin 2 ⊕ V := .inr (a, b, c)
def vx := tk 0 0 0
def vd := tk 0 1 0
def vR := tk 0 2 0
def vT := tk 0 3 0
def vz := tk 14 0 0
def vA := tk 14 1 0
def vB := tk 14 2 0
def l0 : Fin 2 ⊕ V := .inl 0
def l1 : Fin 2 ⊕ V := .inl 1
def vh (i : ℕ) := tk 1 i 0
def vj (i : ℕ) := tk 1 i 1

def expand (i : ℕ) (s : Sym) : Row :=
  Sum.elim (fun a => [if a = 1 then vh i else vj i]) (fun k => [vh i, tk 2 i k]) s

def expr (i : ℕ) (t : Test) : Row :=
  (if t.1 then [tk 3 i 0] else []) ++ (t.2.2.flatMap (expand i) ++
    (if t.2.1 then [tk 3 i 1] else []))

/-- Rows forcing the expression `e` to spell the data. -/
def group (i m : ℕ) (e : Row) : List Row :=
  [ [vd, vx] ++ (e ++ [tk 4 i m, l1, tk 8 i m]),
    [vd, vx] ++ (e ++ [tk 5 i m, l0, tk 9 i m]),
    [tk 10 i m, l1, tk 6 i m] ++ (e ++ [vx, vd]),
    [tk 11 i m, l0, tk 7 i m] ++ (e ++ [vx, vd]),
    [vx, tk 4 i m, l1, tk 12 i m] ]

/-- Two groups forcing the unary variable `k` of test `i` to commute with `1`. -/
def pairRows (i k : ℕ) : List Row :=
  group i (2 * k + 1) [tk 3 i (2 * k + 2), tk 2 i k, vh i, tk 3 i (2 * k + 3)] ++
  group i (2 * k + 2) [tk 3 i (2 * k + 2), vh i, tk 2 i k, tk 3 i (2 * k + 3)]

def testRows (i : ℕ) (t : Test) : List Row :=
  group i 0 (expr i t) ++ t.2.2.flatMap (Sum.elim (fun _ => []) (pairRows i))

def switchRows : List Row :=
  [ [tk 14 3 0, l0, vA, vz, vx, vx, vx, vx, l1, tk 14 3 1],
    [tk 14 4 0, l0, vx, vx, vx, vx, vz, vB, l1, tk 14 4 1],
    [tk 14 5 0, vA, vz, vB, tk 14 5 1] ]

def selectRows (n : ℕ) : List Row :=
  [ vx :: ((range n).map vh ++ [vR, vR, l0, tk 13 3 1]),
    [tk 13 4 0, l1, vT, vT] ++ ((range n).map vj ++ [vx]),
    [tk 13 5 0, vx] ++ ((range n).map vh ++ ((range n).map vj ++ [tk 13 5 1])),
    [tk 13 6 0, vx] ++ ((range n).flatMap (fun i => [vh i, vj i]) ++ [tk 13 6 1]),
    [tk 13 7 0, vx] ++ ((range n).reverse.flatMap (fun i => [vh i, vj i]) ++ [tk 13 7 1]),
    [tk 13 8 0, l1, vx, vd, vd, vd, vd, l0, tk 13 8 1],
    [vd, vx, vh 0, tk 13 9 0, l0, tk 13 9 1] ]

def restRows (ts : List Test) : List Row :=
  selectRows (ts.length + 1) ++
  (range ts.length).flatMap fun i => testRows (i + 1) (ts.getD i (true, true, []))

def rows (ts : List Test) : List Row :=
  let us := ts
  switchRows ++ restRows us

/-! ### Patterns -/

/-- Separator `1 0^L 1` in front of each row. -/
def sep (L : ℕ) : W := 1 :: (rep 0 L ++ [1])

def bound (h : ℕ) (rs : List Row) : ℕ := (h + 4) * rs.flatten.length + 1

def join (L : ℕ) (rs : List Row) : Row :=
  rs.flatMap fun r => (sep L).map Sum.inl ++ r

def bigP (i : Machine × Config) : Row :=
  let rs := rows (tests i.1 i.2)
  join (bound i.1.length rs) rs

theorem bigP_eq (i : Machine × Config) :
    bigP i = join (bound i.1.length (rows (tests i.1 i.2))) (rows (tests i.1 i.2)) := rfl

/-- Natural-number names for the variables. -/
def name (p : Row) : Pattern (Fin 2) := p.map (Sum.map id Encodable.encode)

def P (i : Machine × Config) : Pattern (Fin 2) := name (bigP i)
/-- `Q` is `P` with the variable `z` deleted. -/
def Q (i : Machine × Config) : Pattern (Fin 2) := name ((bigP i).filter fun t => t ≠ vz)

end EPattern
