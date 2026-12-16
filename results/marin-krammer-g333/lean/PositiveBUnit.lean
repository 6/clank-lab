import PositiveShifts

namespace Marin

def bLast (x y z t : Series) : Series := (stepB (x,y,z,t)).2.2.2

theorem bLast_zero (x y z t : Series) : bLast x y z t 0 = x 0 + z 0 := by
  dsimp only [bLast, stepB, shift]
  marin_arith

theorem bLast_one (x y z t : Series) :
    bLast x y z t 1 = x 1 - x 0 - y 0 + z 1 + t 0 := by
  dsimp only [bLast, stepB, shift]
  marin_arith

theorem b_unit_gapA (x t : Series) (i : Nat) :
    gapA x (shift t) i = shift (gapB x t) i := by
  cases i with
  | zero => rfl
  | succ i => rfl

theorem b_unit_gapB (x y z t : Series) (i : Nat) :
    gapB x (bLast x y z t) i = z i + shift (fun j => gapB x t j - gapA x y j) i := by
  cases i with
  | zero => dsimp only [gapA, gapB, bLast, stepB, shift]; marin_arith
  | succ i =>
    cases i <;> dsimp only [gapA, gapB, bLast, stepB, shift] <;> marin_arith

theorem b_unit_cusp_zero {x y z t : Series}
    (hsum : x 0 + z 0 ≤ t 0) (hz : 0 ≤ z 0) :
    Cusp 1 (gapA x (shift t)) (gapB x (bLast x y z t)) := by
  constructor
  · intro i hi
    have : i = 0 := by marin_arith
    subst i
    rfl
  · intro i hi
    marin_arith
  · intro i hi
    cases i <;> marin_arith
  · intro i hi
    have : i = 0 := by marin_arith
    subst i
    rw [b_unit_gapB, shift_zero, Int.add_zero]
    exact hz
  · intro _
    rw [b_unit_gapA, b_unit_gapB, shift_succ, shift_zero, Int.add_zero]
    change z 0 ≤ t 0 - x 0
    marin_arith

theorem b_unit_cusp_two {x y z t : Series}
    (hsum : x 0 ≤ t 0) (hz : z 0 = 0) :
    Cusp 2 (gapA x (shift t)) (gapB x (bLast x y z t)) := by
  constructor
  · intro i hi
    have : i = 0 := by marin_arith
    subst i
    rfl
  · intro i hi
    have : i = 0 := by marin_arith
    subst i
    rw [b_unit_gapB, shift_zero, Int.add_zero, hz]
  · intro i hi
    have : i = 1 := by marin_arith
    subst i
    change 0 ≤ t 0 - x 0
    marin_arith
  · intro i hi
    cases i <;> marin_arith
  · intro hn
    marin_arith

theorem b_unit_gapB_vanish {x y z t : Series} {n : Nat} (hn : 0 < n) (hz : PosAt z n)
    (h : Cusp n (gapA x y) (gapB x t)) (i : Nat) (hi : 2 * i ≤ n) :
    gapB x (bLast x y z t) i = 0 := by
  rw [b_unit_gapB, hz.2 i (by marin_arith)]
  cases i with
  | zero => rfl
  | succ i => rw [shift_succ, h.bVanishing i (by marin_arith), h.aVanishing i (by marin_arith)]; rfl

theorem b_unit_cusp_succ {x y z t : Series} {n : Nat} (hn : 0 < n) (hz : PosAt z n)
    (h : Cusp n (gapA x y) (gapB x t)) :
    Cusp (n + 1) (gapA x (shift t)) (gapB x (bLast x y z t)) := by
  constructor
  · intro i hi
    rw [b_unit_gapA]
    cases i with
    | zero => rfl
    | succ i => exact h.bVanishing i (by marin_arith)
  · intro i hi
    exact b_unit_gapB_vanish hn hz h i (by marin_arith)
  · intro i hi
    rw [b_unit_gapA]
    cases i with
    | zero => marin_arith
    | succ i => exact h.bNonneg i (by marin_arith)
  · intro i hi
    rw [b_unit_gapB_vanish hn hz h i (by marin_arith)]
    exact Arithmetic.le_refl 0
  · intro hi
    marin_arith

/-- The input's first coordinate is a unit. Rotate the output to place that unit first. -/
theorem normalized_B_unit {x y z t : Series} (h : Normalized x y z t) (hx : 0 < x 0) :
    Normal (stepB (x,y,z,t)) := by
  have hy := pos_nonneg_zero h.py
  have hz := pos_nonneg_zero h.pz
  have hsum := h.sum
  have htx : x 0 ≤ t 0 := by marin_arith
  have hout : x 0 ≤ bLast x y z t 0 := by rw [bLast_zero]; marin_arith
  have hrot : Normalized x (shift t) (shift z) (bLast x y z t) := by
    apply normal_one hx (shift_zero t) (shift_zero z) htx (pos_shift h.pz) hout
    intro k hk hp
    obtain ⟨n, hn⟩ := h.pz
    have heq := posAt_unique hp (posAt_shift hn)
    subst k
    cases n with
    | zero =>
      exact b_unit_cusp_zero (by marin_arith) hz
    | succ n =>
      have hz0 := hn.2 0 (Nat.zero_lt_succ n)
      by_cases hy0 : y 0 = 0
      · exact b_unit_cusp_succ (Nat.zero_lt_succ n) hn
          (h.forward.cusp hx hy0 (n + 1) (Nat.zero_lt_succ n) hn)
      · have hzy := posAt_one hz0 (h.forward.twoUnits hx (by marin_arith) hz0)
        have hn1 := posAt_unique hn hzy
        have hn0 : n = 0 := by marin_arith
        subst n
        exact b_unit_cusp_two htx hz0
  exact normalized_rot hrot

/-- The first coordinate is a nonunit and the third is a unit. -/
theorem normalized_B_third {x y z t : Series} (h : Normalized x y z t) (hx : x 0 = 0)
    (hz : 0 < z 0) : Normal (stepB (x,y,z,t)) := by
  change Normalized (shift t) (shift z) x (bLast x y z t)
  apply normal_small (shift_zero t) (shift_zero z) hx
  · rw [bLast_zero, hx, Arithmetic.zero_add]
    exact hz
  · rw [bLast_zero, hx, Arithmetic.zero_add, shift_succ]
    have := h.sum
    have := pos_nonneg_zero h.py
    marin_arith
  · rw [bLast_zero, hx, Arithmetic.zero_add, shift_succ]
    exact Arithmetic.le_refl _
  · rw [bLast_zero, hx, Arithmetic.zero_add]
    exact h.last.following hz hx

end Marin
