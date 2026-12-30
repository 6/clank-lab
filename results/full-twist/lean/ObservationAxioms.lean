import Observations

namespace Observations
open Spokes

/-- Minimality for factorizations of the full twist in the braid group. -/
theorem obs_minimality_in_BraidGroup (n : ℕ) (L : List (Edge × Bool))
    (hL : ∀ x ∈ L, 1 ≤ x.1.1 ∧ x.1.1 < x.1.2 ∧ x.1.2 ≤ n)
    (heq : braidEval n (prodSignedB L) = braidEval n (half n ++ half n)) :
    n * (n - 1) / 2 ≤ L.length ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ n →
      (L.count ((i, j), true) : ℤ) - (L.count ((i, j), false) : ℤ) = 1) ∧
    (L.length = n * (n - 1) / 2 →
      (∀ x ∈ L, x.2 = true) ∧ Challenge.listing n (L.map Prod.fst)) := by
  have hprod : WordInRange n (prodSignedB L) := by
    intro x hx
    obtain ⟨⟨⟨i, j⟩, s⟩, hmem, hs⟩ := List.mem_flatMap.mp hx
    obtain ⟨hi, hij, hj⟩ := hL _ hmem
    have hB := wordInRange_B (n := n) (i := i) (j := j) hi hij hj
    cases s
    · change x ∈ revInv (Challenge.B (i, j)) at hs
      simp only [revInv, List.mem_map, List.mem_reverse] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      exact hB y hy
    · exact hB x hs
  have hfull : WordInRange n (half n ++ half n) := fun x hx =>
    (List.mem_append.mp hx).elim (wordInRange_half n x) (wordInRange_half n x)
  exact obs_minimality n L hL ((obs_braid_equality hprod hfull).mpr heq)

end Observations

/-- info: 'Observations.obs_braid_equality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Observations.obs_braid_equality

/-- info: 'Observations.obs_braid_equality_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Observations.obs_braid_equality_words

/-- info: 'Observations.obs_minimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Observations.obs_minimality

/-- info: 'Observations.obs_dual_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Observations.obs_dual_lift

/-- info: 'Observations.fullTwist_in_BraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Observations.fullTwist_in_BraidGroup

/-- info: 'Observations.obs_minimality_in_BraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Observations.obs_minimality_in_BraidGroup
