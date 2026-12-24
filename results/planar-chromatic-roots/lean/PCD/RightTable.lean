import PCD.State

/-! # The pattern table of the right ring, checked by the kernel -/

namespace PCD

/-- Vertices in the order 7, 2, 6, 11, 1, 3, 0, 4, 5, 8, 9, 10; for each of the last eight, its
earlier neighbours, counted back from it. -/
def stepsR : List (List ℕ) :=
  [[3, 2], [3, 2], [1, 0], [4, 1, 0], [7, 3, 1, 0], [6, 5, 1], [9, 6, 1, 0], [3, 2, 1, 0]]

def tabR : Fin 4 → List T3
  | 0 => [(4, 0, 2), (596, 136, 142), (4826, 998, 982), (10018, 1654, 1640), (7917, 991, 989),
      (2802, 251, 251), (470, 27, 27), (36, 1, 1), (1, 0, 0)]
  | 1 => [(0, 0, 0), (16, 2, 6), (355, 74, 112), (1513, 294, 374), (2076, 322, 379),
      (1137, 129, 143), (272, 20, 21), (28, 1, 1), (1, 0, 0)]
  | 2 => [(0, 0, 0), (4, 2, 0), (294, 74, 68), (1516, 294, 310), (2137, 322, 336),
      (1160, 129, 131), (274, 20, 20), (28, 1, 1), (1, 0, 0)]
  | 3 => [(0, 0, 0), (0, 0, 0), (8, 2, 2), (115, 26, 36), (351, 63, 86), (347, 49, 59),
      (132, 13, 14), (20, 1, 1), (1, 0, 0)]

theorem tabR0 : cntT (wT 4 6 9 5) stepsR [3, 2, 1, 0] 4 = tabR 0 := by decide +kernel
theorem tabR1 : cntT (wT 4 6 9 5) stepsR [2, 0, 1, 0] 3 = tabR 1 := by decide +kernel
theorem tabR2 : cntT (wT 4 6 9 5) stepsR [1, 2, 1, 0] 3 = tabR 2 := by decide +kernel
theorem tabR3 : cntT (wT 4 6 9 5) stepsR [1, 0, 1, 0] 2 = tabR 3 := by decide +kernel

theorem tabR_eq (p : Fin 4) : cntT (wT 4 6 9 5) stepsR (pat p).1 (pat p).2 = tabR p := by
  match p with
  | 0 => exact tabR0
  | 1 => exact tabR1
  | 2 => exact tabR2
  | 3 => exact tabR3

end PCD
