import TrianglePacking.MainBase

/-! Kernel checks of the odd-family endpoints in Table 1. -/

namespace TrianglePacking
namespace KernelOdd

/-- Eight Newton steps give a candidate for the integer square root.
The checker tests both bounding squares, so convergence is not assumed. -/
private def guess (x N : ℕ) : ℕ :=
  let f := fun u => (u + x / u) / 2
  f (f (f (f (f (f (f (f (2 * N))))))))

/-- The integer recurrence of `rip`, with a checked candidate in place of
reducing the well-founded recursion inside `Nat.sqrt`. -/
def checkedRip (A B N : ℕ) : ℕ → ℕ → Option ℕ
  | 0, U => some U
  | k + 1, U =>
    let D := B * U * U + A * N * N
    let x := 4 * A * N ^ 4 / D - (A * N ^ 2 / B + 1)
    let L := guess x N
    if L * L ≤ x ∧ x < (L + 1) * (L + 1) ∧ D ≤ 4 * B * N * N ∧
        L * L * (B * D) + A * N * N * D ≤ 4 * A * B * N ^ 4 ∧ L ≤ 2 * N then
      checkedRip A B N k (2 * N - L) else none

theorem rip_of_checked {A B N k U W : ℕ} (h : checkedRip A B N k U = some W) :
    rip A B N k U = some W := by
  induction k generalizing U with
  | zero => exact h
  | succ k ih =>
    rw [checkedRip] at h
    split at h
    · rename_i ht
      have he := Nat.eq_sqrt.mpr ⟨ht.1, ht.2.1⟩
      simpa only [rip, ← he, ite_eq_left ht.2.2] using ih h
    · contradiction

private def checkedOdd (s : Spec) : Bool :=
  decide (s.E < 17811) &&
  match s.k1 with
  | some k1 =>
    let N := 10 ^ 40
    match checkedRip (3 * (10 ^ 5 + s.E) ^ 2) (4 * 10 ^ 10) N (k1 - 2)
        ((10 ^ 5 + s.E) * (N / 10 ^ 5) / 2 + 1) with
    | none => false
    | some W => decide (W * 10 ^ 5 ≤ 138895 * N)
  | none => decide (3 * (10 ^ 5 + s.E) ^ 2 ≤ 4 * 10 ^ 10)

private theorem odd_of_checked {s : Spec} (h : checkedOdd s = true) : oddOk s = true := by
  simp only [checkedOdd, oddOk, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hb := h.2
  cases hk : s.k1 with
  | none => simpa only [hk] using hb
  | some k =>
    simp only [hk] at hb
    split at hb
    · contradiction
    · rename_i W hw
      simpa only [leB, rip_of_checked hw] using hb

end KernelOdd

set_option maxHeartbeats 4000000 in
/-- One kernel decision per row, including the final unbounded range. -/
theorem odd_ok_kernel : table1.all oddOk = true := by
  simp only [table1, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals apply KernelOdd.odd_of_checked
  all_goals decide +kernel

/-- info: 'TrianglePacking.odd_ok_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_ok_kernel

end TrianglePacking
