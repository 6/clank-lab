import Star.SmallProof

namespace Spider

theorem small_cases
    (scan4 : smallScan 81 4 94 1 [] = true)
    (scan5 : smallScan 243 5 259 1 [] = true)
    (c : Nat) (A : List Arm) (hl : 4 ≤ A.length) (hu : A.length ≤ 5) :
    ¬ Bad 1 c A := by
  intro bad
  let cmp : Arm → Arm → Bool := fun p q => decide (q.2 ≤ p.2)
  let R := A.mergeSort cmp
  have perm : R.Perm A := List.mergeSort_perm _ _
  have sorted : R.Pairwise (fun p q => q.2 ≤ p.2) :=
    (List.pairwise_mergeSort (le := cmp)
      (fun _ _ _ hp hq => decide_eq_true (Nat.le_trans (of_decide_eq_true hq) (of_decide_eq_true hp)))
      (fun a b => by simpa [cmp] using Nat.le_total b.2 a.2) A).imp
      (fun h => of_decide_eq_true h)
  have badR := (bad_perm perm).mpr bad
  have init : active 1 R = [] := List.filterMap_eq_nil_iff.mpr (by
    intro p hp
    have hp := badR.1.2.1 p hp
    simp only [stage, show ¬ armEnd p < 1 by unfold armEnd; omega,
      show ¬ p.2 < 1 by omega, ↓reduceIte])
  have len := perm.length_eq
  by_cases h : A.length = 4
  · have impossible := smallScan_false badR (show R.length = 4 by omega)
      (by decide) rfl (by decide) sorted 94 1 (by decide)
    rw [init] at impossible
    exact Bool.noConfusion (scan4.symm.trans impossible)
  · have impossible := smallScan_false badR (show R.length = 5 by omega)
      (by decide) rfl (by decide) sorted 259 1 (by decide)
    rw [init] at impossible
    exact Bool.noConfusion (scan5.symm.trans impossible)

end Spider
