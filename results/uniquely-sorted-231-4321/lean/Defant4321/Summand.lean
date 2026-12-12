import Defant4321.WordStep

namespace Defant4321

open Unique231 Unique231.Defant

/-- The actual words in a fixed length and height class whose maximum occurs
after exactly `ell` letters. -/
noncomputable def wordsWithLeft (d n h ell : Nat) : Finset (List Nat) :=
  (wordsAt d (n + 1) h).filter fun w => w.idxOf n = ell

theorem mem_wordsWithLeft {d n h ell : Nat} {w : List Nat} :
    w ∈ wordsWithLeft d n h ell ↔ w ∈ wordsAt d (n + 1) h ∧ w.idxOf n = ell :=
  Finset.mem_filter

theorem exists_assemble {n : Nat} {w : List Nat} (hw : w ∈ language (n + 1)) :
    ∃ ell L R, ell ≤ n ∧ L ∈ language ell ∧ R ∈ language (n - ell) ∧
      assemble n (ell,L,R) = w := by
  rw [language_succ] at hw
  obtain ⟨⟨ell,L,R⟩, hp, hw⟩ := Finset.mem_image.mp hw
  obtain ⟨he, hl, hr⟩ := mem_parts.mp hp
  exact ⟨ell, L, R, he, hl, hr, hw⟩

/-- Left length is intrinsic, so obtaining a word in one length summand
recovers exactly the indicated pair of standardized words. -/
theorem exists_assemble_of_wordsWithLeft {d n h ell : Nat} {w : List Nat}
    (hw : w ∈ wordsWithLeft d n h ell) :
    ∃ L R, ell ≤ n ∧ L ∈ language ell ∧ R ∈ language (n - ell) ∧
      assemble n (ell,L,R) = w := by
  obtain ⟨hw, hidx⟩ := mem_wordsWithLeft.mp hw
  obtain ⟨i, L, R, hi, hl, hr, rfl⟩ := exists_assemble (mem_wordsAt.mp hw).1
  obtain rfl : i = ell := (idxOf_assemble hi hl).symm.trans hidx
  exact ⟨L, R, hi, hl, hr, rfl⟩

/-- Recover the standardized right word by removing the maximum and
subtracting the length of the left word from each remaining letter. -/
theorem drop_sub_assemble {n ell : Nat} {L R : List Nat} (hl : L ∈ language ell) :
    ((assemble n (ell,L,R)).drop (ell + 1)).map (· - ell) = R := by
  have hdrop : (assemble n (ell,L,R)).drop (ell + 1) = R.map (· + ell) := by
    unfold assemble
    rw [← language_length hl, List.drop_append]
    simp
  rw [hdrop, List.map_map]
  simp [Function.comp_def]

/-- The nonempty-left summand as a subset of physical words, with both
its split position and its pre-merge height read directly from the word. -/
noncomputable def mergeWords (d n h ell t : Nat) : Finset (List Nat) :=
  (wordsWithLeft (d + 1) n h ell).filter fun w => stackHeight (w.take ell) = some (t + 1)

theorem mem_mergeWords {d n h ell t : Nat} {w : List Nat} :
    w ∈ mergeWords d n h ell t ↔ w ∈ wordsWithLeft (d + 1) n h ell ∧
      stackHeight (w.take ell) = some (t + 1) :=
  Finset.mem_filter

/-- A height-refined summand is in bijection with an actual product of
standardized words. The inverse reads the prefix and shifts the suffix down. -/
noncomputable def mergeEquiv {d n h ell t : Nat}
    (he : ell ≤ n) (he' : 0 < ell) (ht : 0 < t) (hth : t ≤ h) :
    ↥(wordsAt (d + 1) ell (t + 1) ×ˢ wordsAt d (n - ell) (h - t)) ≃
      ↥(mergeWords d n h ell t) := by
  let toWord : ↥(wordsAt (d + 1) ell (t + 1) ×ˢ wordsAt d (n - ell) (h - t)) →
      ↥(mergeWords d n h ell t) := fun p => by
    refine ⟨assemble n (ell,p.val.1,p.val.2), ?_⟩
    obtain ⟨hpL, hpR⟩ := Finset.mem_product.mp p.property
    have hL := (mem_wordsAt.mp hpL).1
    have hR := (mem_wordsAt.mp hpR).1
    apply mem_mergeWords.mpr
    constructor
    · exact mem_wordsWithLeft.mpr ⟨(wordsAt_nonempty_left he he' hL hR).mpr
        ⟨t, ht, hth, hpL, hpR⟩, idxOf_assemble he hL⟩
    · rw [take_assemble hL]
      exact (mem_wordsAt.mp hpL).2.2
  let fromWord : ↥(mergeWords d n h ell t) →
      ↥(wordsAt (d + 1) ell (t + 1) ×ˢ wordsAt d (n - ell) (h - t)) := fun q => by
    refine ⟨(q.val.take ell, (q.val.drop (ell + 1)).map (· - ell)), ?_⟩
    obtain ⟨hq, htake⟩ := mem_mergeWords.mp q.property
    obtain ⟨L, R, _, hl, hr, hw⟩ := exists_assemble_of_wordsWithLeft hq
    have hword := (mem_wordsWithLeft.mp hq).1
    rw [← hw, take_assemble hl] at htake
    rw [← hw] at hword
    obtain ⟨s, _, _, hLs, hRs⟩ := (wordsAt_nonempty_left he he' hl hr).mp hword
    have hst : s = t := by
      have := (mem_wordsAt.mp hLs).2.2
      rw [htake] at this
      simpa using this.symm
    subst s
    rw [Finset.mem_product, ← hw, take_assemble hl, drop_sub_assemble hl]
    exact ⟨hLs, hRs⟩
  refine ⟨toWord, fromWord, ?_, ?_⟩
  · intro p
    have hl := (mem_wordsAt.mp (Finset.mem_product.mp p.property).1).1
    apply Subtype.ext
    change ((assemble n (ell,p.val.1,p.val.2)).take ell,
      ((assemble n (ell,p.val.1,p.val.2)).drop (ell + 1)).map (· - ell)) = p.val
    rw [take_assemble hl, drop_sub_assemble hl]
  · intro q
    obtain ⟨L, R, _, hl, _, hw⟩ :=
      exists_assemble_of_wordsWithLeft (mem_mergeWords.mp q.property).1
    apply Subtype.ext
    change assemble n (ell,q.val.take ell,(q.val.drop (ell + 1)).map (· - ell)) = q.val
    rw [← hw, take_assemble hl, drop_sub_assemble hl]

end Defant4321
