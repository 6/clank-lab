import FlowBatch
/- Offset lists and simultaneous translations on the covering lattice. -/
namespace Potts.FlowTest
variable {d : Nat}
def gridOK (s : Nat) (us : List (V d)) : Prop :=
  us.Nodup ∧ us.length = s^6 ∧ ∀ u ∈ us, (∀ i, 0 ≤ u i ∧ u i < (s : Int)) ∧ (∀ i : Fin d, 6 ≤ i.val → u i = 0) ∧ dist (zero d) u ≤ 6*s
def place (b : V d) (c : Nat) (u : V d) : V d := fun i => b i + (c : Int) * u i
inductive Travel (a : V d) (N : Nat) : Nat → List (V d) → List (V d) → Prop
  | stay (xs) : Travel a N 0 xs xs
  | more {k xs ys zs} (i : Fin d) (forward : Bool)
    (hn : xs.Nodup) (hw : ∀ x ∈ xs, dist a x ≤ N)
    (h : ∃ f : V d → V d, ys = xs.map f ∧ ∀ x ∈ xs, f x = x ∨ f x = step x i (if forward then 1 else -1))
    (tail : Travel a N k ys zs) : Travel a N (k+1) xs zs
inductive Grow (s : Nat) : Nat → List (V d) → List (V d) → Prop
  | stay (xs) : Grow s 0 xs xs
  | more {k xs ys} (i : Fin d) (hi : i.val < 6)
    (hn : xs.Nodup) (hl : s^6 ≤ xs.length)
    (hw : ∀ x ∈ xs, (∀ j : Fin d, 6 ≤ j.val → x j = 0) ∧ dist (zero d) x ≤ 12*s)
    (tail : Grow s k (xs ++ xs.map (fun x => step x i s)) ys) : Grow s (k+1) xs ys

end Potts.FlowTest
