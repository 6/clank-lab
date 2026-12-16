import PositiveShifts

namespace Marin

def aLast (x y z t : Series) : Series := (stepA (x,y,z,t)).2.2.2

theorem aLast_zero (x y z t : Series) : aLast x y z t 0 = x 0 + y 0 + z 0 := by
  dsimp only [aLast, stepA, shift]
  marin_arith

theorem aLast_one (x y z t : Series) :
    aLast x y z t 1 = x 1 + y 1 + z 1 - (x 0 + y 0 + z 0) := by
  dsimp only [aLast, stepA, shift]
  marin_arith

theorem aLast_rotate (x y z t : Series) (i : Nat) :
    aLast x y z t i = aLast y z x t i := by
  cases i with
  | zero => simp only [aLast_zero]; marin_arith
  | succ i =>
    cases i <;> dsimp only [aLast, stepA, shift] <;> marin_arith

theorem aLast_rotate_twice (x y z t : Series) (i : Nat) :
    aLast x y z t i = aLast z x y t i :=
  (aLast_rotate x y z t i).trans (aLast_rotate y z x t i)

theorem a_gap (x y z t : Series) (i : Nat) :
    gapB x (aLast x y z t) i =
      gapA x y i + z i - shift (fun j => gapA x y j + z j) i + shift (shift (gapB x t)) i := by
  cases i with
  | zero => dsimp only [gapA, gapB, aLast, stepA, shift]; marin_arith
  | succ i =>
    cases i <;> dsimp only [gapA, gapB, aLast, stepA, shift] <;> marin_arith

theorem a_gap_vanish {x y z t : Series} {n : Nat} (hz : PosAt z n)
    (h : Cusp n (gapA x y) (gapB x t)) (i : Nat) (hi : 2 * i < n) :
    gapB x (aLast x y z t) i = 0 := by
  rw [a_gap, h.aVanishing i hi, hz.2 i (by marin_arith)]
  cases i with
  | zero => rfl
  | succ i =>
    rw [shift_succ, h.aVanishing i (by marin_arith), hz.2 i (by marin_arith)]
    cases i with
    | zero => rfl
    | succ i => rw [shift_succ, shift_succ, h.bVanishing i (by marin_arith)]; rfl

theorem orientation_A {x y z t u : Series}
    (h : Orientation x y z t) (hu : ∀ i, u i = aLast x y z t i) : Orientation x y z u := by
  refine ⟨h.following, h.twoUnits, ?_⟩
  intro hx hy n hn hz
  have hc := h.cusp hx hy n hn hz
  have hb (i : Nat) (hi : 2 * i < n) : gapB x u i = 0 :=
    (congrArg (fun k : Int => k - x i) (hu i)).trans (a_gap_vanish hz hc i hi)
  refine ⟨hc.aVanishing, fun i hi => hb i (by marin_arith), hc.aNonneg, ?_, ?_⟩
  · intro i hi
    rw [hb i (by marin_arith)]
    exact Arithmetic.le_refl 0
  · intro hn1
    rw [hb 0 (by marin_arith)]
    have := h.following hx hy
    change 0 ≤ y 1 - x 0
    marin_arith

theorem normal_stepA {p : Row} (h : Normal p) : Lift (stepA p) := by
  rcases p with ⟨x,y,z,t⟩
  change Normalized x y z t at h
  by_cases hsum : x 0 + y 0 + z 0 = 0
  · have hx0 := pos_nonneg_zero h.px
    have hy0 := pos_nonneg_zero h.py
    have hz0 := pos_nonneg_zero h.pz
    have hx : x 0 = 0 := by marin_arith
    have hy : y 0 = 0 := by marin_arith
    have hz : z 0 = 0 := by marin_arith
    obtain ⟨hx1, hy1, hz1⟩ := h.small hx hy hz
    have ht := h.unit
    apply lift_of_tail hx hy hz ((aLast_zero x y z t).trans hsum)
    apply normal_three
    · change 0 < x 1
      marin_arith
    · change 0 < y 1
      marin_arith
    · change 0 < z 1
      marin_arith
    · change x 1 + y 1 + z 1 ≤ aLast x y z t 1
      rw [aLast_one, hsum, Arithmetic.sub_zero]
      exact Arithmetic.le_refl _
  · apply Lift.normal
    change Normalized x y z (aLast x y z t)
    have hu0 := aLast_zero x y z t
    refine ⟨h.px, h.py, h.pz, ?_, by rw [hu0]; exact Arithmetic.le_refl _, ?_,
      orientation_A h.forward (fun _ => rfl),
      orientation_A h.next (aLast_rotate x y z t),
      orientation_A h.last (aLast_rotate_twice x y z t)⟩
    · have hx0 := pos_nonneg_zero h.px
      have hy0 := pos_nonneg_zero h.py
      have hz0 := pos_nonneg_zero h.pz
      marin_arith
    · intro hx hy hz
      marin_arith

theorem lift_A {p : Row} (h : Lift p) : Lift (stepA p) := by
  induction h with
  | normal h => exact normal_stepA h
  | shifted _ ih => exact .equiv (stepA_shift _) (.shifted ih)
  | equiv eq _ ih => exact .equiv (stepA_congr eq) ih

end Marin
