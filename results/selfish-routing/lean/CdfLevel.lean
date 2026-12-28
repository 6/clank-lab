import Offsets

/-! Exact level probabilities for the offset law rounded down to the mesh.
The margins exclude clipped cuts. Only the conversion of real comparisons
to integer comparisons requires a positive mesh. -/

namespace Traffic.V2.Offsets
noncomputable section
open Finset

variable {γ κ m ν : ℝ} {K : ℕ} {y a b c d : ℤ}

private theorem level_Ico_filter (hl : 0 < y - b) (hr : y - a ≤ 2 * (K : ℤ)) :
    (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y - b) (y - a)) =
      Ico (y - b).toNat (y - a).toNat := by
  ext i
  simp only [S, mem_filter, mem_range, mem_Ico]
  omega

/-- An integer interval can be summed using the two unclipped cuts. -/
theorem sum_level_Ico (hab : a ≤ b) (hl : 0 < y - b) (hr : y - a ≤ 2 * (K : ℤ)) :
    ∑ i ∈ (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y - b) (y - a)), mass γ κ m ν K i =
      cdf γ κ m ((((y - a : ℤ) : ℝ) - K) * ν) -
      cdf γ κ m ((((y - b : ℤ) : ℝ) - K) * ν) := by
  rw [level_Ico_filter hl hr, sum_interval (by omega), cut_eq (by omega) (by omega),
    cut_eq (by omega) (by omega)]
  have cast_eq (z : ℤ) (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [point, point, cast_eq _ (by omega), cast_eq _ hl.le]

private theorem level_Ioc_filter (K : ℕ) (y a b : ℤ) :
    (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ioc (y - b) (y - a)) =
      (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y + 1 - b) (y + 1 - a)) := by
  ext i
  simp only [S, mem_range, mem_filter, mem_Ioc, mem_Ico]
  omega

/-- Including the right endpoint moves both floor cuts one step to the right. -/
theorem sum_level_Ioc (hab : a ≤ b) (hl : 0 < y + 1 - b) (hr : y + 1 - a ≤ 2 * (K : ℤ)) :
    ∑ i ∈ (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ioc (y - b) (y - a)), mass γ κ m ν K i =
      cdf γ κ m ((((y + 1 - a : ℤ) : ℝ) - K) * ν) -
      cdf γ κ m ((((y + 1 - b : ℤ) : ℝ) - K) * ν) := by
  rw [level_Ioc_filter K y a b, sum_level_Ico hab hl hr]

variable {T : ℝ}

/-- The real comparison uses the original clock in both conventions. -/
theorem filter_level_Ico (hν : 0 < ν) (hT : T = ((y : ℝ) - K) * ν) (a b : ℤ) :
    (S K).filter (fun i => T - b * ν ≤ point ν K i ∧ point ν K i < T - a * ν) =
    (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y - b) (y - a)) := by
  ext i
  simp only [mem_filter, mem_Ico, point, hT, ← sub_mul, mul_le_mul_iff_left₀ hν,
    mul_lt_mul_iff_left₀ hν, sub_right_comm (y : ℝ) (K : ℝ), sub_le_sub_iff_right,
    sub_lt_sub_iff_right]
  norm_cast

theorem filter_level_Ioc (hν : 0 < ν) (hT : T = ((y : ℝ) - K) * ν) (a b : ℤ) :
    (S K).filter (fun i => T - b * ν < point ν K i ∧ point ν K i ≤ T - a * ν) =
    (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ioc (y - b) (y - a)) := by
  ext i
  simp only [mem_filter, mem_Ioc, point, hT, ← sub_mul, mul_le_mul_iff_left₀ hν,
    mul_lt_mul_iff_left₀ hν, sub_right_comm (y : ℝ) (K : ℝ), sub_le_sub_iff_right,
    sub_lt_sub_iff_right]
  norm_cast

theorem sum_real_level_Ico (hν : 0 < ν) (hT : T = ((y : ℝ) - K) * ν)
    (hab : a ≤ b) (hl : 0 < y - b) (hr : y - a ≤ 2 * (K : ℤ)) :
    ∑ i ∈ (S K).filter (fun i => T - b * ν ≤ point ν K i ∧ point ν K i < T - a * ν),
      mass γ κ m ν K i = cdf γ κ m (T - a * ν) - cdf γ κ m (T - b * ν) := by
  rw [filter_level_Ico hν hT, sum_level_Ico hab hl hr, hT]
  push_cast
  ring_nf

theorem sum_real_level_Ioc (hν : 0 < ν) (hT : T = ((y : ℝ) - K) * ν)
    (hab : a ≤ b) (hl : 0 < y + 1 - b) (hr : y + 1 - a ≤ 2 * (K : ℤ)) :
    ∑ i ∈ (S K).filter (fun i => T - b * ν < point ν K i ∧ point ν K i ≤ T - a * ν),
      mass γ κ m ν K i = cdf γ κ m (T + ν - a * ν) - cdf γ κ m (T + ν - b * ν) := by
  rw [filter_level_Ioc hν hT, sum_level_Ioc hab hl hr, hT]
  push_cast
  ring_nf

/-- The difference of the CDF arguments is the exact rounded log width.
Use this also at clock index y + 1 for a right-closed interval. -/
theorem level_width (ν : ℝ) (K : ℕ) (y a b : ℤ) :
    (((y - a : ℤ) : ℝ) - K) * ν - (((y - b : ℤ) : ℝ) - K) * ν =
      ((b - a : ℤ) : ℝ) * ν := by
  push_cast
  ring

/-- Width in real units equals the number of selected mesh atoms times ν. -/
theorem level_width_Ico (ν : ℝ) (hab : a ≤ b) (hl : 0 < y - b)
    (hr : y - a ≤ 2 * (K : ℤ)) :
    (((S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y - b) (y - a))).card : ℝ) * ν =
      (b : ℝ) * ν - (a : ℝ) * ν := by
  rw [level_Ico_filter hl hr, Nat.card_Ico, ← sub_mul]
  congr 1
  exact_mod_cast (show (((y - a).toNat - (y - b).toNat : ℕ) : ℤ) = b - a by omega)

theorem level_width_Ioc (ν : ℝ) (hab : a ≤ b) (hl : 0 < y + 1 - b)
    (hr : y + 1 - a ≤ 2 * (K : ℤ)) :
    (((S K).filter (fun i : ℕ => (i : ℤ) ∈ Ioc (y - b) (y - a))).card : ℝ) * ν =
      (b : ℝ) * ν - (a : ℝ) * ν := by
  rw [level_Ioc_filter K y a b, level_width_Ico ν hab hl hr]

/-- Three consecutive levels. The outer margins suffice for every piece,
including empty ones. The CDF increments telescope without a boundary term. -/
theorem three_levels_Ico (γ κ m ν : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hl : 0 < y - d) (hr : y - a ≤ 2 * (K : ℤ)) :
    let P := fun p q : ℤ =>
      ∑ i ∈ (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ico (y - q) (y - p)), mass γ κ m ν K i
    let x := fun p : ℤ => (((y - p : ℤ) : ℝ) - K) * ν
    let F := fun p => cdf γ κ m (x p)
    P a b = F a - F b ∧ P b c = F b - F c ∧ P c d = F c - F d ∧
    P a b + P b c + P c d = F a - F d ∧
    x a - x b = ((b - a : ℤ) : ℝ) * ν ∧ x b - x c = ((c - b : ℤ) : ℝ) * ν ∧
    x c - x d = ((d - c : ℤ) : ℝ) * ν := by
  dsimp only
  rw [sum_level_Ico hab (by omega) hr, sum_level_Ico hbc (by omega) (by omega),
    sum_level_Ico hcd hl (by omega)]
  exact ⟨rfl, rfl, rfl, by ring, level_width .., level_width .., level_width ..⟩

/-- The same three levels with right-closed intervals. Only the CDF cuts move. -/
theorem three_levels_Ioc (γ κ m ν : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hl : 0 < y + 1 - d) (hr : y + 1 - a ≤ 2 * (K : ℤ)) :
    let P := fun p q : ℤ =>
      ∑ i ∈ (S K).filter (fun i : ℕ => (i : ℤ) ∈ Ioc (y - q) (y - p)), mass γ κ m ν K i
    let x := fun p : ℤ => (((y + 1 - p : ℤ) : ℝ) - K) * ν
    let F := fun p => cdf γ κ m (x p)
    P a b = F a - F b ∧ P b c = F b - F c ∧ P c d = F c - F d ∧
    P a b + P b c + P c d = F a - F d ∧
    x a - x b = ((b - a : ℤ) : ℝ) * ν ∧ x b - x c = ((c - b : ℤ) : ℝ) * ν ∧
    x c - x d = ((d - c : ℤ) : ℝ) * ν := by
  dsimp only
  simp only [level_Ioc_filter]
  exact three_levels_Ico γ κ m ν hab hbc hcd hl hr

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.sum_level_Ico
#print axioms Traffic.V2.Offsets.sum_level_Ioc
#print axioms Traffic.V2.Offsets.filter_level_Ico
#print axioms Traffic.V2.Offsets.filter_level_Ioc
#print axioms Traffic.V2.Offsets.sum_real_level_Ico
#print axioms Traffic.V2.Offsets.sum_real_level_Ioc
#print axioms Traffic.V2.Offsets.level_width
#print axioms Traffic.V2.Offsets.level_width_Ico
#print axioms Traffic.V2.Offsets.level_width_Ioc
#print axioms Traffic.V2.Offsets.three_levels_Ico
#print axioms Traffic.V2.Offsets.three_levels_Ioc
