import Cases
import ReverseCount

namespace HJ

def admissible (k n : ℕ) : Prop :=
  ∃ a : Word, binary (n+1) a ∧ a n = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → (pol n a).eval z ≠ 0) ∧
    ((pol n a).roots.filter fun z => ‖z‖ < 1).card = k

theorem exclusion (cert : Cases.Inputs) (n : ℕ) (hn : 21 ≤ n) (hb : bad n) :
    ¬admissible 2 n ∧ ¬admissible (n-2) n := by
  have h := ReverseCount.exclude_both (Cases.main_of_inputs cert) n
  constructor
  · rintro ⟨a,ha,he,hu,hk⟩
    exact (h a hn hb ha he hu).1 hk
  · rintro ⟨a,ha,he,hu,hk⟩
    exact (h a hn hb ha he hu).2 hk

/-- Only the positive directions are borrowed. See Hare and Jankauskas,
arXiv 1910.13994v1, page 6. The exclusion above uses neither theorem. -/
structure Cited : Prop where
  theorem21 : ∀ k n : ℕ, 7 ≤ n → 3 ≤ k → k ≤ n-3 → admissible k n
  theorem23 : ∀ n : ℕ, (3 ≤ n ∧ n ≤ 20) ∨ (20 < n ∧ ¬bad n) →
    admissible 2 n ∧ admissible (n-2) n

theorem classification (cert : Cases.Inputs) (lit : Cited) (k n : ℕ)
    (hn : 21 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ n-2) :
    ¬admissible k n ↔ bad n ∧ (k = 2 ∨ k = n-2) := by
  constructor
  · intro h
    have edge : k = 2 ∨ k = n-2 := by
      by_contra e
      exact h (lit.theorem21 k n (by omega) (by omega) (by omega))
    refine ⟨?_, edge⟩
    by_contra goodn
    have p := lit.theorem23 n (.inr ⟨by omega,goodn⟩)
    rcases edge with rfl | rfl
    · exact h p.1
    · exact h p.2
  · rintro ⟨hb,rfl|rfl⟩
    · exact (exclusion cert n hn hb).1
    · exact (exclusion cert n hn hb).2

#print axioms exclusion
#print axioms classification
end HJ
