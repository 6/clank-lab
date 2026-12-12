import Defant1243.Challenge
import Defant1243.Recurrence

namespace Defant1243

open Unique231 Unique231.Defant

/-- Standardized 231-avoiding words satisfying the second avoidance test
and finishing the deterministic reading with exactly h roots. -/
noncomputable def wordsAt (avoid : List Nat → Prop) (n h : Nat) : Finset (List Nat) := by
  classical
  exact (language n).filter fun w => avoid w ∧ stackHeight w = some h

noncomputable def A (n h : Nat) : Nat := (wordsAt avoids1243 n h).card
noncomputable def B (n h : Nat) : Nat := (wordsAt avoids132 n h).card

theorem physical_eq_A {n : Nat} (hn : 0 < n) : (physical n).card = A n 1 := by
  classical
  have he : (physical n).image word = wordsAt avoids1243 n 1 := by
    have hf : physical n = (family n).filter (fun p => avoids1243 (word p)) := by
      ext p
      simp only [physical, Finset.mem_filter, Finset.mem_univ, true_and, mem_family]
      tauto
    rw [hf]
    change ((family n).filter (fun p => avoids1243 (word p))).image word = _
    rw [← Finset.filter_image (p := avoids1243), family_words hn]
    simp only [wordsAt, Finset.filter_filter]
    congr 1
    funext w
    exact propext and_comm
  rw [A, ← he, Finset.card_image_of_injOn word_injective.injOn]

/-- Two remaining obligations, stated on different objects. -/
structure Inputs : Prop where
  physical_recurrences : Recurrences A B
  coefficient_extraction : Extracts

theorem main_of_inputs (inputs : Inputs) : Claim := by
  have hc := inputs.coefficient_extraction A B inputs.physical_recurrences
  constructor
  · simpa [← physical_eq_A (by decide : 0 < 1), expected] using hc 0
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [physical_eq_A (by omega)]
    have hm : 2 * (m+1) - 1 = 2*m+1 := by omega
    rw [hm]
    exact hc (m+1)

end Defant1243
