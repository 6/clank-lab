import Defant1243.Step

open scoped BigOperators

namespace Defant1243

open Unique231 Unique231.Defant

private noncomputable def wordCount (avoid : List Nat → Prop) (h : Nat)
    (w : List Nat) : Nat := by
  classical
  exact if avoid w ∧ stackHeight w = some h then 1 else 0

private theorem wordsAt_card_eq_sum (avoid : List Nat → Prop) (n h : Nat) :
    (wordsAt avoid n h).card = ∑ w ∈ language n, wordCount avoid h w := by
  classical
  simp [wordsAt, wordCount]

private theorem count_zero {avoid : List Nat → Prop} (hnil : avoid []) (h : Nat) :
    (wordsAt avoid 0 h).card = if h = 0 then 1 else 0 := by
  classical
  have hheight : stackHeight [] = some 0 := (height_zero_iff []).mpr rfl
  rw [wordsAt_card_eq_sum, language_zero, Finset.sum_singleton]
  simp [wordCount, hnil, hheight, eq_comm]

private theorem count_ground (avoid : List Nat → Prop) (n : Nat) :
    (wordsAt avoid (n+1) 0).card = 0 := by
  classical
  rw [wordsAt_card_eq_sum]
  apply Finset.sum_eq_zero
  intro w hw
  have hheight : stackHeight w ≠ some 0 := by
    intro h
    have hl := language_length hw
    rw [(height_zero_iff w).mp h] at hl
    simp at hl
  simp [wordCount, hheight]

private noncomputable def splitCount (avoid : List Nat → Prop) (n h ell : Nat) : Nat :=
  ∑ L ∈ language ell, ∑ R ∈ language (n-ell),
    wordCount avoid (h+1) (assemble n (ell,L,R))

private theorem count_succ_eq_sum (avoid : List Nat → Prop) (n h : Nat) :
    (wordsAt avoid (n+1) (h+1)).card =
      ∑ ell ∈ Finset.range (n+1), splitCount avoid n h ell := by
  rw [wordsAt_card_eq_sum, sum_language_succ]
  rfl

private theorem splitCount_empty_left (avoid : List Nat → Prop) (n h : Nat)
    (point : ∀ R ∈ language n,
      (avoid (assemble n (0,[],R)) ∧ stackHeight (assemble n (0,[],R)) = some (h+1)) ↔
        (avoid R ∧ stackHeight R = some h)) :
    splitCount avoid n h 0 = (wordsAt avoid n h).card := by
  classical
  rw [splitCount, language_zero, Finset.sum_singleton, Nat.sub_zero,
    wordsAt_card_eq_sum]
  apply Finset.sum_congr rfl
  intro R hr
  simp only [wordCount, point R hr]

private theorem splitCount_empty_right (avoid : List Nat → Prop) (n h : Nat)
    (point : ∀ L ∈ language n,
      (avoid (assemble n (n,L,[])) ∧ stackHeight (assemble n (n,L,[])) = some (h+1)) ↔
        (avoid L ∧ stackHeight L = some (h+2))) :
    splitCount avoid n h n = (wordsAt avoid n (h+2)).card := by
  classical
  rw [splitCount, Nat.sub_self, language_zero, wordsAt_card_eq_sum]
  apply Finset.sum_congr rfl
  intro L hl
  simp only [Finset.sum_singleton, wordCount, point L hl]

private theorem splitCount_A_mixed {n h ell : Nat} {d : List Nat}
    (hd : d ∈ language ell)
    (point : ∀ L ∈ language ell, ∀ R ∈ language (n-ell),
      (avoids1243 (assemble n (ell,L,R)) ∧
        stackHeight (assemble n (ell,L,R)) = some (h+1)) ↔
        (L = d ∧ (2 ≤ ell ∧ ell ≤ h+1) ∧
          (avoids132 R ∧ stackHeight R = some (h+2-ell)))) :
    splitCount avoids1243 n h ell =
      if 2 ≤ ell ∧ ell ≤ h+1 then B (n-ell) (h+2-ell) else 0 := by
  classical
  unfold splitCount
  calc
    -- The left block is fixed, leaving only the right block to count.
    _ = ∑ L ∈ language ell,
        if L = d ∧ (2 ≤ ell ∧ ell ≤ h+1) then B (n-ell) (h+2-ell) else 0 := by
      apply Finset.sum_congr rfl
      intro L hl
      by_cases hL : L = d ∧ (2 ≤ ell ∧ ell ≤ h+1)
      · rw [ite_eq_left hL, B, wordsAt_card_eq_sum]
        apply Finset.sum_congr rfl
        intro R hr
        simp only [wordCount, point L hl R hr]
        simp only [hL.1, hL.2, true_and]
      · rw [ite_eq_right hL]
        apply Finset.sum_eq_zero
        intro R hr
        simp only [wordCount, point L hl R hr]
        exact ite_eq_right (fun hp => hL ⟨hp.1, hp.2.1⟩)
    _ = _ := by
      by_cases he : 2 ≤ ell ∧ ell ≤ h+1
      · simp [he, hd, Finset.sum_ite_eq']
      · simp [he]

private theorem splitCount_B_mixed {n h ell : Nat}
    (point : ∀ L ∈ language ell, ∀ R ∈ language (n-ell),
      ¬ avoids132 (assemble n (ell,L,R))) :
    splitCount avoids132 n h ell = 0 := by
  classical
  unfold splitCount
  apply Finset.sum_eq_zero
  intro L hl
  apply Finset.sum_eq_zero
  intro R hr
  simp [wordCount, point L hl R hr]

private theorem count_succ {avoid : List Nat → Prop} (hnil : avoid []) (n h : Nat)
    (middle : Nat → Nat) (middle_zero : middle 0 = 0) (middle_last : middle n = 0)
    (left : splitCount avoid n h 0 = (wordsAt avoid n h).card)
    (right : 0 < n → splitCount avoid n h n = (wordsAt avoid n (h+2)).card)
    (mixed : ∀ ell, 0 < ell → ell < n → splitCount avoid n h ell = middle ell) :
    (wordsAt avoid (n+1) (h+1)).card =
      (wordsAt avoid n h).card + (wordsAt avoid n (h+2)).card +
        ∑ ell ∈ Finset.range (n+1), middle ell := by
  calc
    _ = ∑ ell ∈ Finset.range (n+1), splitCount avoid n h ell :=
      count_succ_eq_sum avoid n h
    _ = ∑ ell ∈ Finset.range (n+1),
        ((if ell = 0 then (wordsAt avoid n h).card else 0) +
         (if ell = n then (wordsAt avoid n (h+2)).card else 0) + middle ell) := by
      apply Finset.sum_congr rfl
      intro ell hell
      have hel := Finset.mem_range.mp hell
      by_cases hz : ell = 0
      · subst ell
        by_cases hn : n = 0
        · -- At n = 0 the two endpoint indices coincide. The right count is zero.
          subst n
          simp [left, middle_zero, count_zero hnil]
        · simp [left, middle_zero, Ne.symm hn]
      · by_cases hn : ell = n
        · subst ell
          simp [hz, right (Nat.pos_of_ne_zero hz), middle_last]
        · simp [hz, hn, mixed ell (Nat.pos_of_ne_zero hz) (by omega)]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem avoids1243_nil : avoids1243 [] := by
  intro a b c d hs
  have hlength := hs.length_le
  simp at hlength

private theorem avoids132_nil : avoids132 [] := by
  intro a b c hs
  have hlength := hs.length_le
  simp at hlength

/-- The physical counts obey the height-refined recurrences. -/
theorem physical_recurrences : Recurrences A B where
  zeroA := count_zero avoids1243_nil
  zeroB := count_zero avoids132_nil
  groundA := count_ground avoids1243
  groundB := count_ground avoids132
  stepA n h := by
    let middle (ell : Nat) : Nat :=
      if 2 ≤ ell ∧ ell < n ∧ ell ≤ h+1 then B (n-ell) (h+2-ell) else 0
    refine count_succ avoids1243_nil n h middle ?_ ?_ ?_ ?_ ?_
    · simp [middle]
    · simp [middle]
    · exact splitCount_empty_left avoids1243 n h (fun _ hr => A_empty_left hr)
    · intro hn
      exact splitCount_empty_right avoids1243 n h (fun _ hl => A_empty_right hn hl)
    · intro ell he hen
      simpa only [middle, hen, true_and] using
        (splitCount_A_mixed (n := n) (h := h) (descendingWord_mem ell)
          (fun _ hl _ hr => A_mixed he hen hl hr))
  stepB n h := by
    have hleft := splitCount_empty_left avoids132 n h (fun _ hr => B_empty_left hr)
    have hright (hn : 0 < n) :=
      splitCount_empty_right avoids132 n h (fun _ hl => B_empty_right hn hl)
    have hmixed (ell : Nat) (he : 0 < ell) (hen : ell < n) :
        splitCount avoids132 n h ell = 0 :=
      splitCount_B_mixed (fun _ hl _ hr => B_mixed he hen hl hr)
    simpa only [B, Finset.sum_const_zero, add_zero] using
      count_succ avoids132_nil n h (fun _ => 0) rfl rfl hleft hright hmixed

end Defant1243
