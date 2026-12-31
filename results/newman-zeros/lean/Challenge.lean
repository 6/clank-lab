import Endpoint

open Polynomial

namespace Challenge

/-- Count the roots of a Newman polynomial with multiplicity.
Only the coefficients up to n are used. -/
def occurs (k n : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, (a 0 = 1 ∧ ∀ i < n+1, a i = 0 ∨ a i = 1) ∧ a n = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      (∑ i ∈ Finset.range (n+1), C (a i : ℂ) * X^i).eval z ≠ 0) ∧
    ((∑ i ∈ Finset.range (n+1), C (a i : ℂ) * X^i).roots.filter
      fun z => ‖z‖ < 1).card = k

example (certificates : HJ.Cases.Inputs) (n : ℕ) (hn : 21 ≤ n)
    (h : n % 30 ∈ ([1, 7, 15, 21, 25, 27] : List ℕ)) :
    ¬occurs 2 n ∧ ¬occurs (n-2) n :=
  HJ.exclusion certificates n hn h

example (certificates : HJ.Cases.Inputs) (cited : HJ.Cited) (k n : ℕ)
    (hn : 21 ≤ n) (lo : 2 ≤ k) (hi : k ≤ n-2) :
    ¬occurs k n ↔ n % 30 ∈ ([1, 7, 15, 21, 25, 27] : List ℕ) ∧
      (k = 2 ∨ k = n-2) :=
  HJ.classification certificates cited k n hn lo hi

example (c : HJ.Cases.Inputs) : ¬occurs 19 21 :=
  (HJ.exclusion c 21 (by decide) (by unfold HJ.bad; decide)).2

example (c : HJ.Cases.Inputs) (h : HJ.Cited) : occurs 2 22 := by
  by_contra bad
  have := ((HJ.classification c h 2 22 (by decide) (by decide) (by decide)).mp bad).1
  exact (by unfold HJ.bad; decide : ¬HJ.bad 22) this

/-- info: 'HJ.exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HJ.exclusion

/-- info: 'HJ.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HJ.classification
end Challenge
