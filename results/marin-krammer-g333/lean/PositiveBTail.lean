import PositiveBUnit

namespace Marin

theorem b_tail_gapA (x y t : Series) (i : Nat) :
    gapA t y i = gapA x y i - shift (gapB x t) i := by
  cases i <;> dsimp only [gapA, gapB, shift] <;> marin_arith

theorem b_tail_gapB (x y z t : Series) (i : Nat) :
    gapB t (tail (bLast z x y t)) i =
      gapA x y (i + 1) + z (i + 1) - z i + shift z i := by
  dsimp only [gapA, gapB, tail, bLast, stepB, shift]
  marin_arith

theorem b_tail_gapB_low {x y z t : Series} {n : Nat} (hz : PosAt z n) (i : Nat)
    (hi : i + 1 < n) : gapB t (tail (bLast z x y t)) i = gapA x y (i + 1) := by
  have hq : shift z i = 0 := by
    cases i with
    | zero => rfl
    | succ i => exact hz.2 i (by marin_arith)
  rw [b_tail_gapB, hz.2 (i + 1) hi, hz.2 i (by marin_arith), hq]
  marin_arith

theorem b_tail_gapA_shift_zero {x y t : Series} {k : Nat}
    (h : Cusp (k + 1) (gapA x y) (gapB x t)) (i : Nat) (hi : 2 * i ≤ k) :
    gapA t y i = 0 := by
  rw [b_tail_gapA, h.aVanishing i (by marin_arith)]
  cases i with
  | zero => rfl
  | succ i => rw [shift_succ, h.bVanishing i (by marin_arith)]; rfl

theorem b_tail_cusp {x y z t : Series} {k : Nat} (hk : 0 < k) (hz : PosAt z (k + 1))
    (h : Cusp (k + 1) (gapA x y) (gapB x t)) :
    Cusp k (gapA t y) (gapB t (tail (bLast z x y t))) := by
  constructor
  · intro i hi
    exact b_tail_gapA_shift_zero h i (by marin_arith)
  · intro i hi
    rw [b_tail_gapB_low hz i (by marin_arith)]
    exact h.aVanishing (i + 1) (by marin_arith)
  · intro i hi
    rw [b_tail_gapA_shift_zero h i (by marin_arith)]
    exact Arithmetic.le_refl 0
  · intro i hi
    rw [b_tail_gapB_low hz i (by marin_arith)]
    exact h.aNonneg (i + 1) (by marin_arith)
  · intro h1
    rw [b_tail_gapB_low hz 0 (by marin_arith), b_tail_gapA x y t 1, shift_succ, h.bVanishing 0 (by marin_arith), Arithmetic.sub_zero]
    exact Arithmetic.le_refl _

/-- The sole unit of the input triple is its second coordinate.
Use the cyclic names in which that coordinate is x, then divide the output by q. -/
theorem lift_B_second {x y z t : Series} (h : Normalized x y z t) (hx : 0 < x 0)
    (hy : y 0 = 0) (hz : z 0 = 0) : Lift (stepB (z,x,y,t)) := by
  apply lift_of_tail (shift_zero t) (shift_zero y) hz
    ((bLast_zero z x y t).trans (by rw [hz, hy]; rfl))
  change Normalized t y (tail z) (tail (bLast z x y t))
  obtain ⟨n, hn⟩ := h.pz
  cases n with
  | zero =>
    have := hn.1
    marin_arith
  | succ k =>
    have hc := h.forward.cusp hx hy (k + 1) (Nat.zero_lt_succ k) hn
    have ht := h.unit
    have hsum := h.sum
    have hy1 := h.forward.following hx hy
    by_cases hk : k = 0
    · subst k
      have hz1 := hn.1
      have hfirst := hc.first rfl
      change t 0 - x 0 ≤ y 1 - x 0 at hfirst
      apply normal_two ht hy hz1 (by marin_arith)
      change t 0 + z 1 ≤ bLast z x y t 1
      rw [bLast_one, hz, Arithmetic.sub_zero]
      marin_arith
    · have hkpos : 0 < k := by marin_arith
      have hb0 := hc.bVanishing 0 (by marin_arith)
      change t 0 - x 0 = 0 at hb0
      have hz1 := hn.2 1 (by marin_arith)
      have hp := posAt_tail hn
      have hzt : tail z 0 = 0 := hz1
      have htu : t 0 ≤ tail (bLast z x y t) 0 := by
        change t 0 ≤ bLast z x y t 1
        rw [bLast_one, hz, hz1]
        marin_arith
      apply normal_one ht hy hzt (by marin_arith) ⟨k, hp⟩ htu
      intro m _ hm
      have heq := posAt_unique hm hp
      subst m
      exact b_tail_cusp hkpos hn hc

/-- All three first coordinates are nonunits. Dividing the output by q gives two units. -/
theorem lift_B_small {x y z t : Series} (h : Normalized x y z t)
    (hx : x 0 = 0) (hy : y 0 = 0) (hz : z 0 = 0) : Lift (stepB (x,y,z,t)) := by
  apply lift_of_tail (shift_zero t) (shift_zero z) hx
    ((bLast_zero x y z t).trans (by rw [hx, hz]; rfl))
  change Normalized t z (tail x) (tail (bLast x y z t))
  obtain ⟨hx1, _, hz1⟩ := h.small hx hy hz
  have ht := h.unit
  apply normal_two ht hz (Arithmetic.lt_of_lt_of_le ht hx1) hz1
  change t 0 + x 1 ≤ bLast x y z t 1
  rw [bLast_one, hx, hy]
  marin_arith

theorem normal_stepB {p : Row} (h : Normal p) : Lift (stepB p) := by
  rcases p with ⟨x,y,z,t⟩
  change Normalized x y z t at h
  by_cases hx : 0 < x 0
  · exact .normal (normalized_B_unit h hx)
  · have hx0 : x 0 = 0 := by have := pos_nonneg_zero h.px; marin_arith
    by_cases hz : 0 < z 0
    · exact .normal (normalized_B_third h hx0 hz)
    · have hz0 : z 0 = 0 := by have := pos_nonneg_zero h.pz; marin_arith
      by_cases hy : 0 < y 0
      · exact lift_B_second (normalized_rot h) hy hz0 hx0
      · have hy0 : y 0 = 0 := by have := pos_nonneg_zero h.py; marin_arith
        exact lift_B_small h hx0 hy0 hz0

theorem lift_B {p : Row} (h : Lift p) : Lift (stepB p) := by
  induction h with
  | normal h => exact normal_stepB h
  | shifted _ ih => exact .equiv (stepB_shift _) (.shifted ih)
  | equiv eq _ ih => exact .equiv (stepB_congr eq) ih

end Marin
