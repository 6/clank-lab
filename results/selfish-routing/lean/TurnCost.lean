import ScheduleScore

/-! Post-step price bounds for a single schedule. Every step contributes,
including those discarded by the retention rule. -/

namespace Traffic.V2.Schedule
open Finset Curl
noncomputable section

variable {g : Grid} {α : Type} (C : Config g α) (b : Stage) (x : Fin g.m → α)

local notation "T" => (path C b x)

/-- Regroup the steps by their site, with zero contribution from unvisited sites. -/
theorem terminal_weight (W : Profile g.m) :
    (∑ i, ((T).row (T).count i - (T).start i) * W i) =
      ∑ r ∈ range (T).count, C.τ * W ((T).site r) := by
  simp only [Walk.row, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_eq_single ((T).site r)]
  · rw [bump, ite_eq_left rfl]
    rfl
  · intro i _ hi
    simp [bump, hi]
  · simp

/-- The total increment counts all turns, irrespective of prices. -/
theorem terminal_sum :
    (∑ i, ((T).row (T).count i - (T).start i)) = ((T).count : ℝ) * C.τ := by
  simpa using terminal_weight C b x (fun _ => 1)

variable (Y : Prices g.m) (W : Profile g.m)

/-- Only an upper bound on the signed post-step price is needed here. -/
theorem paid_le_terminal (reg : Regular C) (hz : b.z ∈ g.S)
    (hp : ∀ r < (T).count, Y.price ((T).row (r+1)) ((T).site r) ≤ W ((T).site r)) :
    paid C b x Y ≤ ∑ i, ((T).row (T).count i - (T).start i) * W i := by
  rw [terminal_weight, paid]
  apply sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_left (hp r (mem_range.mp hr))
    ((valid C b x reg hz).pos r (mem_range.mp hr)).le

theorem paid_le_increment_cap (F : Profile g.m) (reg : Regular C) (hz : b.z ∈ g.S)
    (hW : ∀ i, 0 ≤ W i)
    (hp : ∀ r < (T).count, Y.price ((T).row (r+1)) ((T).site r) ≤ W ((T).site r))
    (hc : ∀ i, (T).row (T).count i - (T).start i ≤ F i) :
    paid C b x Y ≤ ∑ i, F i * W i := by
  exact (paid_le_terminal C b x Y W reg hz hp).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (hW i))

theorem increment_le_terminal (reg : Regular C) (hz : b.z ∈ g.S) (i : Fin g.m) :
    (T).row (T).count i - (T).start i ≤ (T).row (T).count i := by
  have hs := (valid C b x reg hz).grid 0 (Nat.zero_le _)
  rw [Walk.first] at hs
  exact sub_le_self _ (g.pos.le.trans (g.least _ (hs i)))

theorem paid_le_cap (F : Profile g.m) (reg : Regular C) (hz : b.z ∈ g.S)
    (hW : ∀ i, 0 ≤ W i)
    (hp : ∀ r < (T).count, Y.price ((T).row (r+1)) ((T).site r) ≤ W ((T).site r))
    (hc : ∀ i, (T).row (T).count i ≤ F i) :
    paid C b x Y ≤ ∑ i, F i * W i :=
  paid_le_increment_cap C b x Y W F reg hz hW hp fun i =>
    (increment_le_terminal C b x reg hz i).trans (hc i)

/-- Charge the ordinary budget on all sites and add the exceptional terms.
Only the ordinary summands need to be nonnegative for this enlargement. -/
private theorem split_sum_le {m : ℕ} (S : Finset (Fin m)) (A D : Profile m)
    (hA : ∀ i, 0 ≤ A i) :
    (∑ i, if i ∈ S then D i else A i) ≤ (∑ i, A i) + ∑ i ∈ S, D i := by
  have he : (∑ i ∈ S, D i) = ∑ i, if i ∈ S then D i else 0 := by
    rw [← sum_filter]
    simp
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    exact le_add_of_nonneg_left (hA i)
  · simp [hi]

variable (S : Finset (Fin g.m)) (C' : Profile g.m) {b0 U B : ℝ}

theorem paid_le_split_increment (reg : Regular C) (hz : b.z ∈ g.S)
    (hb : 0 ≤ b0) (hW : ∀ i, 0 ≤ W i) (hC : ∀ i ∈ S, 0 ≤ C' i)
    (hB : ∑ i, W i ≤ B)
    (hp : ∀ r < (T).count, Y.price ((T).row (r+1)) ((T).site r) ≤
      if (T).site r ∈ S then C' ((T).site r) else W ((T).site r))
    (hc : ∀ i, (T).row (T).count i - (T).start i ≤ if i ∈ S then U else b0) :
    paid C b x Y ≤ b0 * B + ∑ i ∈ S, U * C' i := by
  have hn (i : Fin g.m) : 0 ≤ if i ∈ S then C' i else W i := by
    split
    · exact hC i ‹i ∈ S›
    · exact hW i
  refine (paid_le_increment_cap C b x Y _ _ reg hz hn hp hc).trans ?_
  calc
    _ = ∑ i, if i ∈ S then U * C' i else b0 * W i := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ ≤ (∑ i, b0 * W i) + ∑ i ∈ S, U * C' i :=
      split_sum_le S _ _ fun i => mul_nonneg hb (hW i)
    _ ≤ _ := by
      rw [← mul_sum]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hB hb) _

theorem paid_le_split (reg : Regular C) (hz : b.z ∈ g.S)
    (hb : 0 ≤ b0) (hW : ∀ i, 0 ≤ W i) (hC : ∀ i ∈ S, 0 ≤ C' i)
    (hB : ∑ i, W i ≤ B)
    (hp : ∀ r < (T).count, Y.price ((T).row (r+1)) ((T).site r) ≤
      if (T).site r ∈ S then C' ((T).site r) else W ((T).site r))
    (hc : ∀ i, (T).row (T).count i ≤ if i ∈ S then U else b0) :
    paid C b x Y ≤ b0 * B + ∑ i ∈ S, U * C' i :=
  paid_le_split_increment C b x Y W S C' reg hz hb hW hC hB hp fun i =>
    (increment_le_terminal C b x reg hz i).trans (hc i)

theorem count_mul_le_split_increment (hb : 0 ≤ b0)
    (hc : ∀ i, (T).row (T).count i - (T).start i ≤ if i ∈ S then U else b0) :
    ((T).count : ℝ) * C.τ ≤ (g.m : ℝ) * b0 + U * S.card := by
  rw [← terminal_sum]
  calc
    _ ≤ ∑ i : Fin g.m, if i ∈ S then U else b0 := sum_le_sum fun i _ => hc i
    _ ≤ (∑ _i : Fin g.m, b0) + ∑ _i ∈ S, U :=
      split_sum_le S (fun _ => b0) (fun _ => U) fun _ => hb
    _ = _ := by simp [mul_comm U]

theorem count_mul_le_split (reg : Regular C) (hz : b.z ∈ g.S) (hb : 0 ≤ b0)
    (hc : ∀ i, (T).row (T).count i ≤ if i ∈ S then U else b0) :
    ((T).count : ℝ) * C.τ ≤ (g.m : ℝ) * b0 + U * S.card :=
  count_mul_le_split_increment C b x S hb fun i =>
    (increment_le_terminal C b x reg hz i).trans (hc i)

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.terminal_weight
#print axioms Traffic.V2.Schedule.terminal_sum
#print axioms Traffic.V2.Schedule.paid_le_terminal
#print axioms Traffic.V2.Schedule.paid_le_increment_cap
#print axioms Traffic.V2.Schedule.increment_le_terminal
#print axioms Traffic.V2.Schedule.paid_le_cap
#print axioms Traffic.V2.Schedule.paid_le_split_increment
#print axioms Traffic.V2.Schedule.paid_le_split
#print axioms Traffic.V2.Schedule.count_mul_le_split_increment
#print axioms Traffic.V2.Schedule.count_mul_le_split
