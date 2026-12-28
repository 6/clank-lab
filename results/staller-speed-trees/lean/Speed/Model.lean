import Std

/- A rooted tree is a vertex with a list of outgoing branches.
   add a b places a new edge from the root of a to the root of b. -/
inductive T where
  | tip
  | add (a b : T)
open T

inductive Cut : T → T → T → Prop where
  | here : Cut (add a b) a b
  | left : Cut a x y → Cut (add a b) (add x b) y
  | right : Cut b x y → Cut (add a b) (add a x) y

-- At most k rounds of joins, equivalently at most k edge ranks.
inductive Built : Nat → T → Prop where
  | tip : Built 0 .tip
  | idle : Built k t → Built (k+1) t
  | join : Cut t x y → Built k x → Built k y → Built (k+1) t

/- The host tree, grouped into two levels at a time. Every black node
   must keep each white child. At white, choose one black child. -/
mutual
inductive Host where
  | leaf
  | more (rest : Host) (children : Choices)
inductive Choices where
  | nil
  | cons (child : Host) (rest : Choices)
end

mutual
inductive Keeps : Host → T → Prop where
  | leaf : Keeps .leaf tip
  | more : Keeps a x → Picks bs y → Keeps (.more a bs) (add x y)
inductive Picks : Choices → T → Prop where
  | first : Keeps b y → Picks (.cons b bs) y
  | later : Picks bs y → Picks (.cons b bs) y
end

def sub : T → Host
  | tip => .leaf
  | add a b => .more (sub a) (.cons (sub b) .nil)

def largest : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs =>
    let (y,ys) := largest xs
    if y ≤ x then (x,xs) else (y,x::ys)

def pay (h : Nat) (ds : List Nat) :=
  let (m,rest) := largest ds
  (m-h) :: rest

def greedy : Nat → List Nat → Bool
  | 0, ds => ds.all (· == 0)
  | k+1, ds => greedy k (pay (2^k) ds)

def low : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, ds => if greedy k ds then low k ds
               else 2^k + low k (pay (2^k) ds)

def price (k : Nat) (ds : List Nat) : Option Nat :=
  if greedy k ds then some (low k ds) else none

def cheaper : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

mutual
def demands (k : Nat) : Host → Option (List Nat)
  | .leaf => some []
  | .more a bs => do
    let ds ← demands k a
    let b ← best k bs
    return (b+1)::ds
def best (k : Nat) : Choices → Option Nat
  | .nil => none
  | .cons b bs => cheaper ((demands k b).bind (price k)) (best k bs)
end

-- The two functions that call each other, together.
abbrev passes (k : Nat) : (Host → Option (List Nat)) × (Choices → Option Nat) :=
  (demands k, best k)

def wins (roots : List Host) (k : Nat) : Bool :=
  roots.any fun h => (((passes k).1 h).bind (price k)).isSome

def BDK (roots : List Host) (k : Nat) : Prop :=
  ∃ h ∈ roots, ∃ t, Keeps h t ∧ Built k t

def Claim : Prop :=
  (∀ roots k, wins roots k = true ↔ BDK roots k) ∧
  (∀ t k, wins [sub t] k = true ↔ Built k t)

-- Spare rounds are allowed. The mask records rounds available at the root.
inductive Fits : Nat → T → Nat → Prop where
  | tip : Fits 0 .tip 0
  | skip : Fits k t m → Fits (k+1) t m
  | spare : Fits k t m → Fits (k+1) t (2^k+m)
  | cut : Cut t x y → Fits k x m → Built k y → Fits (k+1) t (2^k+m)

inductive Split : Nat → Nat → Nat → Nat → Prop where
  | nil : Split 0 0 0 0
  | skip : Split k m a b → Split (k+1) m a b
  | left : Split k m a b → Split (k+1) (2^k+m) (2^k+a) b
  | right : Split k m a b → Split (k+1) (2^k+m) a (2^k+b)

inductive Pack (k : Nat) : Nat → List Nat → Prop where
  | nil : m < 2^k → Pack k m []
  | cons : Split k m a b → Pack k a ds → d ≤ b → Pack k m (d::ds)

def Opt (p : Nat → Prop) (v : Option Nat) : Prop :=
  (∀ m, p m → ∃ n, v = some n ∧ n ≤ m) ∧ (∀ n, v = some n → p n)

def Branch : Prop := ∀ k a b m, Fits k (add a b) m ↔
  ∃ x y z, Split k m x y ∧ Fits k a x ∧ Fits k b z ∧ z < y

def Allocation : Prop := ∀ k ds, Opt (fun m => Pack k m ds) (price k ds)

def Optimize : Prop := Branch → Allocation → ∀ k h,
  Opt (fun m => ∃ t, Keeps h t ∧ Fits k t m) ((demands k h).bind (price k))

structure Inputs : Prop where
  branch : Branch
  allocation : Allocation
  optimize : Optimize
  rounds : ∀ k t, Built k t ↔ ∃ m, Fits k t m
  forced : ∀ t y, Keeps (sub t) y ↔ y = t

theorem main_of_inputs (i : Inputs) : Claim := by
  have go : ∀ roots k, wins roots k = true ↔ BDK roots k := by
    intro roots k
    simp only [wins, List.any_eq_true, Option.isSome_iff_exists, BDK]
    constructor
    · rintro ⟨h,hh,m,hm⟩
      obtain ⟨t,ht,hf⟩ := (i.optimize i.branch i.allocation k h).2 m hm
      exact ⟨h,hh,t,ht,(i.rounds k t).mpr ⟨m,hf⟩⟩
    · rintro ⟨h,hh,t,ht,hb⟩
      obtain ⟨m,hf⟩ := (i.rounds k t).mp hb
      obtain ⟨n,hn,_⟩ := (i.optimize i.branch i.allocation k h).1 m ⟨t,ht,hf⟩
      exact ⟨h,hh,n,hn⟩
  refine ⟨go, fun t k => ?_⟩
  rw [go]
  simp [BDK, i.forced]
