import Std

/- Finite definitions for FlowTest.wired in MoveProof.lean. No
   statistical-mechanics lemma imported. Positive rational bond odds u/v give exp β = 1 + u/v. -/
namespace Potts

structure Odds where
  u : Nat
  v : Nat
  hu : 0 < u
  hv : 0 < v

abbrev V (d : Nat) := Fin d → Int
def zero (d : Nat) : V d := fun _ => 0
def step {d} (x : V d) (i : Fin d) (s : Int) : V d :=
  fun j => if i = j then x j + s else x j
def dist {d} (x y : V d) : Nat :=
  ((List.finRange d).map fun i => (x i - y i).natAbs).sum

def vectors {α : Type} (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => xs.flatMap fun a => (vectors xs n).map fun f => Fin.cases a f

-- Cell [-n,n]^d, with the outgoing positive bonds stored at each vertex.
abbrev Mark (d q : Nat) := Fin q × (Fin d → Bool)
abbrev State (d q : Nat) := V d → Mark d q
def cube (d n : Nat) := vectors ((List.range (2*n+1)).map fun (i : Nat) => (i : Int) - n) d
def wrap {d} (n : Nat) (x : V d) : V d :=
  fun i => (x i + n) % ((2*n+1 : Nat) : Int) - n

def fields {d q} (marks : List (Mark d q)) (base : State d q) :
    List (V d) → List (State d q)
  | [] => [base]
  | x::xs => marks.flatMap fun a => (fields marks base xs).map fun f y =>
      if (List.finRange d).all (fun i => y i == x i) then a else f y

def worlds (d q n : Nat) : List (State d q) :=
  if h : 0 < q then
    let marks := (List.finRange q).flatMap fun a =>
      (vectors [true,false] d).map fun b => (a,b)
    (fields marks (fun _ => (⟨0,h⟩, fun _ => false)) (cube d n)).map
      fun f x => f (wrap n x)
  else []

def weight {d q} (t : Odds) (n : Nat) (f : State d q) : Nat :=
  ((cube d n).map fun x => ((List.finRange d).map fun i =>
    if (f x).2 i then
      if (f x).1 = (f (step x i 1)).1 then t.u else 0
    else t.v).prod).prod

open scoped Classical
noncomputable def mass (d q : Nat) (t : Odds) (n : Nat) (E : State d q → Prop) :=
  ((worlds d q n).map fun f => if E f then weight t n f else 0).sum

inductive Path {d q} (f : State d q) (x : V d) : V d → Prop
  | start : Path f x x
  | forward {y} (i : Fin d) : Path f x y → (f y).2 i = true → Path f x (step y i 1)
  | back {y} (i : Fin d) : Path f x y → (f (step y i (-1))).2 i = true →
      Path f x (step y i (-1))

def rim {d} (n : Nat) (x : V d) := ∃ i, (x i).natAbs = n
def wired {d q} (n : Nat) (f : State d q) :=
  ∀ x ∈ cube d n, rim n x → (f x).1.val = 0

-- The first hit of the rim precedes any wrap. Bonds across the seam
-- have two fixed spins and cancel in the probability ratio.
noncomputable def hit (d q : Nat) (t : Odds) (n : Nat) :=
  mass d q t n fun f => wired n f ∧ ∃ x, Path f (zero d) x ∧ rim n x

def Ordered (d q : Nat) (s : Odds) :=
  ∃ k : Nat, ∀ n : Nat, 0 < n → mass d q s n (wired n) ≤ k * hit d q s n

-- The rational right-limit formulation of a critical wired jump.
def Claim (d q : Nat) :=
  ∀ s t : Odds, s.u * t.v < t.u * s.v → Ordered d q s →
    ∀ n : Nat, 0 < n → mass d q t n (wired n) ≤ 1000 * hit d q t n

def Cross {d q} (x : V d) (r : Nat) (f : State d q) :=
  (f x).1.val = 0 ∧ ∃ y, Path f x y ∧ dist x y = r

def R (d k : Nat) := d^2 * 8^k
inductive Leaves {d} : V d → Nat → List (V d) → Prop
  | leaf (x) : Leaves x 0 [x]
  | fork {x y k a b} : dist x y = 4 * R d k →
      Leaves x k a → Leaves y k b → Leaves x (k+1) (a ++ b)

def Exceptional {d q} (x : V d) (f : State d q) :=
  let neighbours := (List.finRange d).flatMap fun i => [step x i 1, step x i (-1)]
  let a := (neighbours.filter fun y => (f y).1.val == 0).length
  2*d*(125+q) < 125*q*a

def Pack {d} (xs bs : List (V d)) :=
  bs.Pairwise (fun x y => 20 < dist x y) ∧
  (∀ b ∈ bs, ∃ x ∈ xs, dist x b ≤ d^2) ∧
  ∀ x ∈ xs, (bs.filter fun b => dist x b ≤ d^2).length ≤ d^2

def Sparse (d q : Nat) (t : Odds) (k N : Nat) :=
  ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
    (2^(d/125000))^bs.length * mass d q t N (fun f => ∀ b ∈ bs, Exceptional b f)
      ≤ mass d q t N (fun _ => True)

def Branch (d q : Nat) (t : Odds) :=
  (100*2*d*t.u)^125 * (t.u+t.v)^(2*d) ≤ (99*q*(t.u+t.v))^125 * t.v^(2*d)

def Small (d q : Nat) (t : Odds) :=
  ∃ n, 0 < n ∧ 1000 * hit d q t n < mass d q t n (wired n)

def AlongLeaves (d q : Nat) (t : Odds) (k N : Nat) :=
  ∀ xs, Leaves (zero d) k xs →
    (2^(d^2/1000))^xs.length *
      mass d q t N (fun f => ∀ x ∈ xs, Cross x (d^2) f) ≤ mass d q t N (fun _ => True)

-- All fields are obligations. N is a half side, k a tree height.
structure Inputs (d q : Nat) : Prop where
  comparison : ∀ s t : Odds, s.u*t.v < t.u*s.v → Ordered d q s →
    t.u+t.v ≤ 2*d*t.u ∧ ∃ c : Nat, ∀ r : Nat, ∃ M : Nat, ∀ N ≥ M,
      mass d q t N (fun _ => True) ≤ c * mass d q t N (Cross (zero d) r)
  pressure : ∀ t, Small d q t → Branch d q t
  domination : ∀ t : Odds, t.u+t.v ≤ 2*d*t.u → Small d q t →
    ∀ k, ∃ M : Nat, ∀ N ≥ M, Sparse d q t k N
  paths : ∀ t k N, 2 * R d k < N → Branch d q t → Sparse d q t k N →
    AlongLeaves d q t k N
  cover : ∀ t k N, 2 * R d k < N → AlongLeaves d q t k N →
    2^k * mass d q t N (Cross (zero d) (R d k)) < mass d q t N (fun _ => True)

theorem main_of_inputs {d q : Nat} (h : Inputs d q) : Claim d q := by
  intro s t hst hs n hn
  apply Nat.le_of_not_gt
  intro hfail
  have small : Small d q t := ⟨n, hn, hfail⟩
  obtain ⟨hl, c, lower⟩ := h.comparison s t hst hs
  obtain ⟨a, ha⟩ := lower (R d c)
  obtain ⟨b, hb⟩ := h.domination t hl small c
  let N := a + b + 2 * R d c + 1
  have big : 2 * R d c < N := by unfold N; omega
  have packed := h.paths t c N big (h.pressure t small) (hb N (by unfold N; omega))
  have upper := h.cover t c N big packed
  have lowerN := ha N (by unfold N; omega)
  exact Nat.not_lt_of_ge (Nat.le_trans lowerN
    (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))) upper

#print axioms main_of_inputs
end Potts
