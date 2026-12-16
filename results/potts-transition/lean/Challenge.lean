import Leaf

open Potts

/- Each world assigns a color and d outgoing bond bits at every site of
   [-n,n]^d and repeats periodically. Each closed bit weighs v and each open
   bit weighs u for matching endpoints, zero otherwise. The exact enumeration
   and the two inductive definitions are in Route.lean.
   Path starts at x and extends along any open edge, in either direction.
   Leaves x 0 is [x]. At height j+1 concatenate the height-j lists rooted
   at x and at any y at Manhattan distance 4 * R d j from x. -/
open scoped Classical

namespace Statement
noncomputable def sumWeights (d q : Nat) (t : Odds) (n : Nat) (E : State d q → Prop) :=
  ((worlds d q n).map fun f => if E f then weight t n f else 0).sum

def pins {d q} (n : Nat) (f : State d q) :=
  ∀ x ∈ cube d n, (∃ i, (x i).natAbs = n) → (f x).1.val = 0

noncomputable def reach (d q : Nat) (t : Odds) (n : Nat) :=
  sumWeights d q t n fun f =>
    pins n f ∧ ∃ x, Path f (zero d) x ∧ ∃ i, (x i).natAbs = n

def crossing {d q} (x : V d) (r : Nat) (f : State d q) :=
  (f x).1.val = 0 ∧ ∃ y, Path f x y ∧ dist x y = r

example {d q : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q) :
    ∀ s t : Odds, s.u * t.v < t.u * s.v →
    (∃ K : Nat, ∀ n : Nat, 0 < n → sumWeights d q s n (pins n) ≤ K * reach d q s n) →
    ∀ n : Nat, 0 < n → sumWeights d q t n (pins n) ≤ 1000 * reach d q t n :=
  FlowTest.wired hd hq

example {d q : Nat} (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (t : Odds)
    (hs : ∃ n, 0 < n ∧ 1000 * reach d q t n < sumWeights d q t n (pins n))
    (hl : t.u+t.v ≤ 2*d*t.u) (k c : Nat) :
    ∃ N ≥ c, 2 * (d^2 * 8^k) < N ∧ ∀ xs, Leaves (zero d) k xs →
      (2^(d^2/1000))^xs.length *
      sumWeights d q t N (fun f => ∀ x ∈ xs, crossing x (d^2) f) ≤ sumWeights d q t N (fun _ => True) :=
  FlowTest.leaf_bound hd hq t hs hl k c

end Statement

example : (worlds 1 3 1).length = 216 := by decide +kernel
example : wrap 2 (fun _ : Fin 1 => -3) 0 = 2 := by decide +kernel
example : dist (zero 2) (step (zero 2) 1 (-3)) = 3 := by decide +kernel

/-- info: 'Potts.FlowTest.wired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Potts.FlowTest.wired

/-- info: 'Potts.FlowTest.leaf_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Potts.FlowTest.leaf_bound
