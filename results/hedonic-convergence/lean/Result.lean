import BinaryPotential
import NeutralCycles
import SteepCycle
import SignedCore

namespace Club

theorem completedInputs : Inputs where
  simple := binaryAdvances
  cubic := binaryMeter
  additive := additiveAdvances
  travelling := travellingLoop
  boundary a ha hratio hflat := tripleLoop a ha 2 le_rfl (le_of_eq hratio.symm) hflat

private theorem exists_change {a : Scale} (hn : ¬ Flat a) :
    ∃ j : ℕ, 2 ≤ j ∧ a j ≠ a (j + 1) := by
  by_contra h
  apply hn
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : a k = a (k + 1) := Classical.byContradiction fun ne => h ⟨k, hk, ne⟩
    exact hk'.symm.trans ih

private theorem signedObstruction (a : Scale) (ha : Positive a) (hn : ¬ Flat a) :
    SignedLoop a := by
  by_cases small : ∃ k : ℕ, 2 ≤ k ∧ a k ≠ a (k + 1) ∧ a k < 2 * a (k + 1)
  · obtain ⟨k, hk, hne, hlt⟩ := small
    exact (travellingLoop a ha k hk hne hlt).toSigned
  have large (k : ℕ) (hk : 2 ≤ k) (hne : a k ≠ a (k + 1)) :
      2 * a (k + 1) ≤ a k :=
    le_of_not_gt fun hlt => small ⟨k, hk, hne, hlt⟩
  by_cases last : ∃ k : ℕ, 2 ≤ k ∧ a k ≠ a (k + 1) ∧ a (k + 1) = a (k + 2)
  · obtain ⟨k, hk, hne, he⟩ := last
    exact (tripleLoop a ha k hk (large k hk hne) he).toSigned
  obtain ⟨j, hj, hne⟩ := exists_change hn
  have tail (k : ℕ) (hk : j ≤ k) : a k ≠ a (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base => exact hne
    | succ k hk ih => exact fun he => last ⟨k, hj.trans hk, ih, he⟩
  apply steepLoop a ha (j + 2) (by omega)
  · have h := large (j + 1) (by omega) (tail (j + 1) (by omega))
    simpa only [show j + 2 - 1 = j + 1 by omega] using h
  · exact large (j + 2) (by omega) (tail (j + 2) (by omega))

theorem result : FullClaim := by
  refine ⟨main_of_inputs completedInputs, ?_⟩
  intro a ha
  constructor
  · intro hu
    by_contra hn
    exact repeat_signed_loop (signedObstruction a ha hn) hu
  · intro hf V L _ _ _ w hw _
    exact finite_ascent (additiveAdvances V L w hw a ha hf)

#print axioms result

end Club
