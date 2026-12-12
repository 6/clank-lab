import Defant4321.Summand

namespace Defant4321

open Unique231 Unique231.Defant
open scoped BigOperators

noncomputable def C (d n h : Nat) : Nat := (wordsAt d n h).card

theorem C_zero_length (d h : Nat) : C d 0 h = if h = 0 then 1 else 0 := by
  classical
  have hnil : stackHeight [] = some 0 := (height_zero_iff []).mpr rfl
  rw [C, wordsAt, language_zero, Finset.filter_singleton]
  by_cases hh : h = 0
  · simp [hh, boundedDecrease_nil, hnil]
  · simp [hh, Ne.symm hh, boundedDecrease_nil, hnil]

theorem C_zero_bound (n h : Nat) : C 0 (n + 1) h = 0 := by
  unfold C
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, hdec, _⟩ := mem_wordsAt.mp hw
  cases w with
  | nil => simpa using language_length hw
  | cons x xs =>
    have h : [x].Sublist (x :: xs) := (List.nil_sublist xs).cons_cons x
    have := hdec [x] h (by simp)
    simp at this

theorem C_zero_height (d n : Nat) : C d (n + 1) 0 = 0 := by
  unfold C
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, _, hheight⟩ := mem_wordsAt.mp hw
  have hnil := (height_zero_iff w).mp hheight
  simpa [hnil] using language_length hw

private theorem wordsWithLeft_empty_left {d n h : Nat} (hh : 0 < h) :
    wordsWithLeft (d + 1) n h 0 =
      (wordsAt d n (h - 1)).image (fun R => assemble n (0,[],R)) := by
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨L, R, _, hl, hr, rfl⟩ := exists_assemble_of_wordsWithLeft hw
    have hnil : L = [] := by simpa [language_zero] using hl
    subst L
    exact ⟨R, ((wordsAt_empty_left (by simpa using hr)).mp
      (mem_wordsWithLeft.mp hw).1).2, rfl⟩
  · rintro ⟨R, hr, rfl⟩
    have hR := (mem_wordsAt.mp hr).1
    exact mem_wordsWithLeft.mpr ⟨(wordsAt_empty_left hR).mpr ⟨hh, hr⟩,
      idxOf_assemble (Nat.zero_le n) (by simp [language_zero])⟩

private theorem card_empty_left (d n h : Nat) :
    (wordsWithLeft (d + 1) n h 0).card = if 0 < h then C d n (h - 1) else 0 := by
  by_cases hh : 0 < h
  · rw [ite_eq_left hh, wordsWithLeft_empty_left hh, C]
    apply Finset.card_image_of_injOn
    intro R _ S _ heq
    simpa [assemble] using heq
  · rw [ite_eq_right hh]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨L, R, _, hl, hr, rfl⟩ := exists_assemble_of_wordsWithLeft hw
    have hnil : L = [] := by simpa [language_zero] using hl
    subst L
    exact hh ((wordsAt_empty_left (by simpa using hr)).mp (mem_wordsWithLeft.mp hw).1).1

/-- At a fixed positive left length the pre-merge height partitions the
actual words into disjoint summands, each counted by the split equivalence. -/
theorem card_nonempty_left {d n h ell : Nat} (he : ell ≤ n) (he' : 0 < ell) :
    (wordsWithLeft (d + 1) n h ell).card =
      ∑ t ∈ Finset.range (h + 1),
        if 0 < t then C (d + 1) ell (t + 1) * C d (n - ell) (h - t) else 0 := by
  let slice (t : Nat) := if 0 < t then mergeWords d n h ell t else ∅
  have hs (t : Nat) (w : List Nat) : w ∈ slice t ↔ 0 < t ∧ w ∈ mergeWords d n h ell t := by
    by_cases ht : 0 < t <;> simp [slice, ht]
  have hu : wordsWithLeft (d + 1) n h ell = (Finset.range (h + 1)).biUnion slice := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, hs]
    constructor
    · intro hw
      obtain ⟨L, R, _, hl, hr, hw'⟩ := exists_assemble_of_wordsWithLeft hw
      have hword := (mem_wordsWithLeft.mp hw).1
      rw [← hw'] at hword
      obtain ⟨t, ht, hth, hL, _⟩ := (wordsAt_nonempty_left he he' hl hr).mp hword
      refine ⟨t, by omega, ht, mem_mergeWords.mpr ⟨hw, ?_⟩⟩
      rw [← hw', take_assemble hl]
      exact (mem_wordsAt.mp hL).2.2
    · rintro ⟨t, _, _, hw⟩
      exact (mem_mergeWords.mp hw).1
  rw [hu, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro t ht
    by_cases ht' : 0 < t
    · rw [ite_eq_left ht', show slice t = mergeWords d n h ell t by simp [slice, ht']]
      have hth : t ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have hc := Fintype.card_congr (mergeEquiv (d := d) he he' ht' hth)
      simpa [Finset.card_product, C] using hc.symm
    · simp [slice, ht']
  · intro s _ t _ hst
    apply Finset.disjoint_left.mpr
    intro w hws hwt
    have hS := (mem_mergeWords.mp ((hs s w).mp hws).2).2
    have hT := (mem_mergeWords.mp ((hs t w).mp hwt).2).2
    exact hst (by simpa using hS.symm.trans hT)

private theorem wordsAt_partition (d n h : Nat) :
    wordsAt d (n + 1) h = (Finset.range (n + 1)).biUnion (wordsWithLeft d n h) := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_wordsWithLeft]
  constructor
  · intro hw
    obtain ⟨ell, L, R, he, hl, _, rfl⟩ := exists_assemble (mem_wordsAt.mp hw).1
    exact ⟨ell, by omega, hw, idxOf_assemble he hl⟩
  · rintro ⟨_, _, hw, _⟩
    exact hw

/-- The physical height-refined recurrence. Here `t` is the
post-merge height on the left and the right block may be empty. -/
theorem C_succ (d n h : Nat) :
    C (d + 1) (n + 1) h =
      (if 0 < h then C d n (h - 1) else 0) +
        ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range (h + 1),
          if 0 < t then C (d + 1) (i + 1) (t + 1) * C d (n - (i + 1)) (h - t) else 0 := by
  rw [C, wordsAt_partition, Finset.card_biUnion]
  · rw [Finset.sum_range_succ', card_empty_left, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact card_nonempty_left (by omega) (by omega)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    exact hij ((mem_wordsWithLeft.mp hwi).2.symm.trans (mem_wordsWithLeft.mp hwj).2)

theorem C_eq_zero_of_length_lt_height {d n h : Nat} (hnh : n < h) : C d n h = 0 := by
  induction n using Nat.strong_induction_on generalizing d h with
  | ind n ih =>
    cases n with
    | zero =>
      simp [C_zero_length, Nat.ne_of_gt hnh]
    | succ n =>
      cases d with
      | zero => exact C_zero_bound n h
      | succ d =>
        rw [C_succ]
        apply Nat.add_eq_zero_iff.mpr
        constructor
        · split
          · exact ih n (by omega) (by omega)
          · rfl
        · apply Finset.sum_eq_zero
          intro i hi
          have hi' := Finset.mem_range.mp hi
          apply Finset.sum_eq_zero
          intro t ht
          have ht' := Finset.mem_range.mp ht
          split
          · by_cases hleft : i + 1 < t + 1
            · rw [ih (i + 1) (by omega) hleft, zero_mul]
            · rw [ih (n - (i + 1)) (by omega) (by omega), mul_zero]
          · rfl

theorem C_eq_zero_of_pos_length {d n : Nat} (hn : 0 < n) : C d n 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact C_zero_height d m

end Defant4321
