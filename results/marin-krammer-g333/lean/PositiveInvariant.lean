import Endpoint
import PositiveArithTactic

namespace Marin

/-- A specified index is the first nonzero coefficient, and is positive. -/
def PosAt (x : Series) (n : Nat) : Prop :=
  0 < x n ∧ ∀ i, i < n → x i = 0

def tail (x : Series) : Series := fun i => x (i + 1)

@[simp] theorem shift_zero (x : Series) : shift x 0 = 0 := rfl
@[simp] theorem shift_succ (x : Series) (i : Nat) : shift x (i + 1) = x i := rfl

theorem pos_unit {x : Series} (h : 0 < x 0) : Pos x :=
  ⟨0, h, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem posAt_one {x : Series} (h0 : x 0 = 0) (h1 : 0 < x 1) : PosAt x 1 :=
  ⟨h1, fun i hi => by
    have : i = 0 := by marin_arith
    subst i
    exact h0⟩

theorem posAt_shift {x : Series} {n : Nat} (h : PosAt x n) : PosAt (shift x) (n + 1) := by
  refine ⟨h.1, ?_⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h.2 i (by marin_arith)

theorem pos_shift {x : Series} (h : Pos x) : Pos (shift x) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, posAt_shift hn⟩

theorem posAt_tail {x : Series} {n : Nat} (h : PosAt x (n + 1)) : PosAt (tail x) n :=
  ⟨h.1, fun i hi => h.2 (i + 1) (by marin_arith)⟩

theorem posAt_unique {x : Series} {m n : Nat} (hm : PosAt x m) (hn : PosAt x n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := hn.2 m h
    have := hm.1
    marin_arith
  · exact h
  · have := hm.2 n h
    have := hn.1
    marin_arith

theorem posAt_nonneg_zero {x : Series} {n : Nat} (h : PosAt x n) : 0 ≤ x 0 := by
  cases n with
  | zero => exact Arithmetic.le_of_lt h.1
  | succ n => rw [h.2 0 (Nat.zero_lt_succ n)]; exact Arithmetic.le_refl 0

theorem pos_nonneg_zero {x : Series} (h : Pos x) : 0 ≤ x 0 := by
  obtain ⟨n, hn⟩ := h
  exact posAt_nonneg_zero hn

def gapA (x y : Series) : Series := fun i => y i - shift x i
def gapB (x t : Series) : Series := fun i => t i - x i

/-- Cusp bounds for a row with one nonzero constant among its first three series. -/
structure Cusp (n : Nat) (a b : Series) : Prop where
  aVanishing : ∀ i, 2 * i < n → a i = 0
  bVanishing : ∀ i, 2 * i + 1 < n → b i = 0
  aNonneg : ∀ i, 2 * i = n → 0 ≤ a i
  bNonneg : ∀ i, 2 * i + 1 = n → 0 ≤ b i
  first : n = 1 → b 0 ≤ a 1

/-- The inequalities for one cyclic orientation of a normalized row.
With two units, the third series has order one. This supplies the order-two
cusp bounds when a B step turns such a row into a row with one unit. -/
structure Orientation (x y z t : Series) : Prop where
  following : 0 < x 0 → y 0 = 0 → x 0 ≤ y 1
  twoUnits : 0 < x 0 → 0 < y 0 → z 0 = 0 → 0 < z 1
  cusp : 0 < x 0 → y 0 = 0 →
    ∀ n, 0 < n → PosAt z n → Cusp n (gapA x y) (gapB x t)

structure Normalized (x y z t : Series) : Prop where
  px : Pos x
  py : Pos y
  pz : Pos z
  unit : 0 < t 0
  sum : x 0 + y 0 + z 0 ≤ t 0
  small : x 0 = 0 → y 0 = 0 → z 0 = 0 → t 0 ≤ x 1 ∧ t 0 ≤ y 1 ∧ t 0 ≤ z 1
  forward : Orientation x y z t
  next : Orientation y z x t
  last : Orientation z x y t

def Normal (p : Row) : Prop := Normalized p.1 p.2.1 p.2.2.1 p.2.2.2

theorem normalized_rot {x y z t : Series} (h : Normalized x y z t) : Normalized y z x t :=
  ⟨h.py, h.pz, h.px, h.unit, by have := h.sum; marin_arith,
   fun hy hz hx => let ⟨a,b,c⟩ := h.small hx hy hz; ⟨b,c,a⟩,
   h.next, h.last, h.forward⟩

theorem orientation_nonunit {x y z t : Series} (h : x 0 = 0) : Orientation x y z t := by
  constructor
  · intro hx
    marin_arith
  · intro hx
    marin_arith
  · intro hx
    marin_arith

theorem orientation_units {x y z t : Series} (hy : 0 < y 0)
    (hz : z 0 = 0 → 0 < z 1) : Orientation x y z t := by
  constructor
  · intro _ hy0
    marin_arith
  · exact fun _ _ => hz
  · intro _ hy0
    marin_arith

theorem normal_small {x y z t : Series} (hx : x 0 = 0) (hy : y 0 = 0) (hz : z 0 = 0)
    (ht : 0 < t 0) (hx1 : t 0 ≤ x 1) (hy1 : t 0 ≤ y 1) (hz1 : t 0 ≤ z 1) :
    Normalized x y z t :=
  ⟨⟨1, posAt_one hx (Arithmetic.lt_of_lt_of_le ht hx1)⟩,
   ⟨1, posAt_one hy (Arithmetic.lt_of_lt_of_le ht hy1)⟩,
   ⟨1, posAt_one hz (Arithmetic.lt_of_lt_of_le ht hz1)⟩,
   ht, by marin_arith, fun _ _ _ => ⟨hx1, hy1, hz1⟩,
   orientation_nonunit hx, orientation_nonunit hy, orientation_nonunit hz⟩

theorem normal_one {x y z t : Series} (hx : 0 < x 0) (hy : y 0 = 0) (hz : z 0 = 0)
    (hxy : x 0 ≤ y 1) (pz : Pos z) (hsum : x 0 ≤ t 0)
    (hc : ∀ n, 0 < n → PosAt z n → Cusp n (gapA x y) (gapB x t)) :
    Normalized x y z t := by
  refine ⟨pos_unit hx, ⟨1, posAt_one hy (Arithmetic.lt_of_lt_of_le hx hxy)⟩, pz,
    Arithmetic.lt_of_lt_of_le hx hsum, by marin_arith, ?_, ?_, orientation_nonunit hy, orientation_nonunit hz⟩
  · intro hx0
    marin_arith
  · exact ⟨fun _ _ => hxy, fun _ hypos => by marin_arith, fun _ _ => hc⟩

theorem normal_two {x y z t : Series} (hx : 0 < x 0) (hy : y 0 = 0) (hz : 0 < z 0)
    (hy1 : x 0 ≤ y 1) (hsum : x 0 + z 0 ≤ t 0) : Normalized x y z t := by
  have hy1pos := Arithmetic.lt_of_lt_of_le hx hy1
  refine ⟨pos_unit hx, ⟨1, posAt_one hy hy1pos⟩, pos_unit hz, by marin_arith, by marin_arith,
    ?_, ?_, orientation_nonunit hy, orientation_units hx (fun _ => hy1pos)⟩
  · intro hx0
    marin_arith
  · refine ⟨fun _ _ => hy1, fun _ hypos => by marin_arith, ?_⟩
    intro _ _ n hn hp
    have hz0 := hp.2 0 hn
    marin_arith

theorem normal_three {x y z t : Series} (hx : 0 < x 0) (hy : 0 < y 0) (hz : 0 < z 0)
    (hsum : x 0 + y 0 + z 0 ≤ t 0) : Normalized x y z t := by
  refine ⟨pos_unit hx, pos_unit hy, pos_unit hz, by marin_arith, hsum, ?_,
    orientation_units hy ?_, orientation_units hz ?_, orientation_units hx ?_⟩
  all_goals intro h; marin_arith

theorem normal_seed : Normal seed := by
  apply normal_small <;> decide

end Marin
