import MvpLargestFibre

/-! Conjecture 6.1 of Selig and Zhu, in the spot-to-car convention.
Cars and spots are numbered from zero. `fwdCount` counts length-`n`
preference lists by executing the forward parking procedure. -/

open MvpLargestFibre

namespace Challenge

set_option maxRecDepth 2048

/-- The car in each spot of `(n-2,n-1,n-3,...,0)`. -/
def splitOutcome {n : Nat} (hn : 2 ≤ n) (s : Fin n) : Fin n :=
  if h : s.val = 0 then ⟨n - 2, by omega⟩
  else if h : s.val = 1 then ⟨n - 1, by omega⟩
  else ⟨n - 1 - s.val, by omega⟩

/-- The car in each spot of `(n-2,n-1,n-4,n-3,n-5,...,0)`. -/
def doubleSwapOutcome {n : Nat} (hn : 4 ≤ n) (s : Fin n) : Fin n :=
  if h : s.val = 2 then ⟨n - 4, by omega⟩
  else if h : s.val = 3 then ⟨n - 3, by omega⟩
  else splitOutcome (by omega) s

def fiber {n : Nat} (outcome : Fin n → Fin n) : Nat :=
  fwdCount n n (some ∘ outcome)

def Conjecture61 : Prop :=
  ∀ n : Nat, ∀ hn : 6 ≤ n, ∀ p : FinPerm n,
    fiber p.toFun ≤ fiber (splitOutcome (n := n) (by omega))

private theorem split_eq (n : Nat) (hn : 2 ≤ n) :
    splitOutcome hn = (splitRightTwoPerm n hn).toFun := by
  funext s
  apply Fin.ext
  by_cases h0 : s.val = 0
  · simp [splitOutcome, splitRightTwoPerm, h0]
  by_cases h1 : s.val = 1
  · simp [splitOutcome, splitRightTwoPerm, h1]; omega
  · have h2 : ¬ s.val < 2 := by omega
    simp [splitOutcome, splitRightTwoPerm, h0, h1, h2]

private theorem doubleSwap_eq (n : Nat) (hn : 4 ≤ n) :
    doubleSwapOutcome hn = (doubleSwapPerm n hn).toFun := by
  funext s
  by_cases h2 : s.val = 2
  · apply Fin.ext
    simp [doubleSwapOutcome, doubleSwapPerm, h2]
  by_cases h3 : s.val = 3
  · apply Fin.ext
    simp [doubleSwapOutcome, doubleSwapPerm, h3]; omega
  · have h : s.val < 2 ∨ 4 ≤ s.val := by omega
    rw [doubleSwapOutcome, dite_eq_right h2, dite_eq_right h3, split_eq]
    apply Fin.ext
    rcases h with hs | hs
    · simp [splitRightTwoPerm, doubleSwapPerm, hs]
    · have hlt2 : ¬ s.val < 2 := by omega
      have hlt4 : ¬ s.val < 4 := by omega
      simp [splitRightTwoPerm, doubleSwapPerm, hlt2, hlt4]

theorem split_beaten (n : Nat) (hn : 10 ≤ n) :
    fiber (splitOutcome (n := n) (by omega)) <
      fiber (doubleSwapOutcome (n := n) (by omega)) := by
  rw [split_eq, doubleSwap_eq]
  exact doubleSwapPerm_gt_splitRightTwoPerm n hn

theorem conjecture61_false : ¬ Conjecture61 := by
  intro h
  have le := h 10 (by decide) (doubleSwapPerm 10 (by decide))
  have heq := doubleSwap_eq 10 (by decide)
  change fiber (doubleSwapPerm 10 (by decide)).toFun ≤
    fiber (splitOutcome (n := 10) (by decide)) at le
  rw [← heq] at le
  exact (Nat.not_lt_of_ge le) (split_beaten 10 (by decide))

theorem counts_at_ten :
    fiber (splitOutcome (n := 10) (by decide)) = 2383 ∧
    fiber (doubleSwapOutcome (n := 10) (by decide)) = 2391 ∧
    fiber tauPerm10.toFun = 2400 := by
  rw [split_eq, doubleSwap_eq]
  exact ⟨splitRightTwo_ten_eq, doubleSwap_ten_eq, tau_ten_eq⟩

-- Two cars both prefer spot zero. Car 1 takes zero and car 0 moves right.
example : (mvpParkList 2 [0, 0]).map (fun street => (street 0, street 1)) =
    some (some 1, some 0) := rfl

-- When both cars prefer the rightmost spot, no vacancy lies to its right.
example : (mvpParkList 2 [1, 1]).isNone = true := rfl

end Challenge

/-- info: 'Challenge.split_beaten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.split_beaten

/-- info: 'Challenge.conjecture61_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.conjecture61_false

/-- info: 'Challenge.counts_at_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.counts_at_ten
