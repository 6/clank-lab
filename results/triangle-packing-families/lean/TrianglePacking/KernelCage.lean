import TrianglePacking.CageBase

/-! Kernel proofs of the cage bound and Proposition 9. A fourth-power grid concentrates
cells near the right endpoint, where the bound is tightest. We check 20 blocks of 60
cells with the original interval computation and apply `cell_sound` unchanged. -/

namespace TrianglePacking
namespace KernelCage

/-- Endpoints in units of 10⁻¹⁶. The distance to the right endpoint decreases as
the fourth power of the number of remaining steps, rounded down to whole units. -/
private def grid (i : ℕ) : ℕ :=
  1781100000000000 - 1781100000000000 * (1200 - i) ^ 4 / 1200 ^ 4

private def block (j : ℕ) : Bool :=
  (List.range 60).all fun i =>
    cell 138895 (↑(grid (j * 60 + i)), ↑(grid (j * 60 + i + 1)))

-- Each decision is a separate kernel lemma, limiting peak reduction memory.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem checked (j : ℕ) (hj : j < 20) : block j = true := by
  interval_cases j <;> decide +kernel

/-- A crossing between consecutive endpoints. Even monotonicity is unnecessary. -/
private theorem locate (g : ℕ → ℕ) (n : ℕ) (x : ℝ) (hl : (g 0 : ℝ) ≤ x)
    (hr : x < g n) : ∃ i < n, (g i : ℝ) ≤ x ∧ x < g (i + 1) := by
  induction n with
  | zero => exact (not_lt_of_ge hl hr).elim
  | succ n ih =>
    rcases lt_or_ge x (g n : ℝ) with h | h
    · obtain ⟨i, hi, hix⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hix⟩
    · exact ⟨n, Nat.lt_succ_self n, h, hr⟩

/-- Locate the block, then the cell within that block. The two searches use the
same endpoint function as the certificate, including integer rounding. -/
theorem cover {s : ℝ} (hs : 0 ≤ s) (hs' : s < 17811 / 100000) :
    ∃ I, cell 138895 I = true ∧ In s I := by
  have hl : (grid 0 : ℝ) ≤ s * 10 ^ 16 := by
    rw [show grid 0 = 0 by decide, Nat.cast_zero]
    positivity
  have hr : s * 10 ^ 16 < (grid (20 * 60) : ℝ) := by
    rw [show grid (20 * 60) = 1781100000000000 by decide]
    push_cast
    linarith
  obtain ⟨j, hj, hjl, hjr⟩ := locate (fun j => grid (j * 60)) 20 _ hl hr
  obtain ⟨i, hi, hil, hir⟩ := locate (fun i => grid (j * 60 + i)) 60 _ hjl
    (by simpa only [Nat.add_mul, Nat.one_mul] using hjr)
  have h := List.all_eq_true.mp (checked j hj) i (List.mem_range.mpr hi)
  refine ⟨_, h, ?_, ?_⟩
  · push_cast
    exact hil
  · push_cast
    exact hir.le

end KernelCage

/-- The full cage bound on the original range of excesses. -/
theorem CagePattern.need_kernel {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 17811 / 100000)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : 138895 / 10 ^ 5 < z s (k - 2) := by
  obtain ⟨_, h1, h2⟩ := KernelCage.cover hs hs'
  have h3 := cell_sound h1 h2 p
  have h4 := (p.ripple.values hs).1 (k - 2) le_rfl
  have h5 := p.closes
  have h6 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub hk]; norm_num
  rw [h6] at h5
  push_cast at h3
  linarith

/-- Proposition 9, including the case `k = 2`. -/
theorem CagePattern.excess_kernel {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : 2 / √3 - 1 < s := by
  by_contra hh
  push Not at hh
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have h4 : (1 + s) * √3 ≤ 2 := by rw [← le_div_iff₀ h3']; linarith
  have hsq : ((1 + s) * √3) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow, h3] at hsq
  have hY : Y s ≤ 1 := by unfold Y; linarith
  have need := p.need_kernel hk hs (by nlinarith)
  have h6 := z_le_fix hs hY (k - 2)
  have := Real.sqrt_nonneg (1 - Y s)
  linarith

end TrianglePacking

/-- info: 'TrianglePacking.CagePattern.need_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.CagePattern.need_kernel

/-- info: 'TrianglePacking.CagePattern.excess_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrianglePacking.CagePattern.excess_kernel
